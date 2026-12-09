// Sonora - serveur. Aucun identifiant de compte dans les URL : le serveur ne se fie qu'au cookie de session.
const express = require("express");
const { Pool } = require("pg");
const bcrypt = require("bcryptjs");
const crypto = require("crypto");
const path = require("path");

const app = express();
const PORT = process.env.PORT || 3000;
const DATABASE_URL = process.env.DATABASE_URL;
if (!DATABASE_URL) { console.error("DATABASE_URL manquant"); process.exit(1); }

const pool = new Pool({ connectionString: DATABASE_URL, ssl: { rejectUnauthorized: false } });
const SESSION_DAYS = 14;
const MAX_AUDIO = 15 * 1024 * 1024;

/* ---------- Base de données ---------- */
async function migrate() {
  await pool.query(`
    CREATE TABLE IF NOT EXISTS users (
      id SERIAL PRIMARY KEY,
      email TEXT UNIQUE NOT NULL,
      name TEXT NOT NULL,
      password_hash TEXT NOT NULL,
      totp_secret TEXT,
      totp_enabled BOOLEAN NOT NULL DEFAULT FALSE,
      created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS sessions (
      token_hash TEXT PRIMARY KEY,
      user_id INT REFERENCES users(id) ON DELETE CASCADE,
      expires_at TIMESTAMPTZ NOT NULL
    );
    CREATE TABLE IF NOT EXISTS tracks (
      id SERIAL PRIMARY KEY,
      owner_id INT REFERENCES users(id) ON DELETE CASCADE,
      title TEXT NOT NULL,
      artist TEXT NOT NULL DEFAULT 'Artiste inconnu',
      album TEXT NOT NULL DEFAULT '',
      description TEXT NOT NULL DEFAULT '',
      mime TEXT NOT NULL,
      audio BYTEA NOT NULL,
      cover BYTEA,
      cover_mime TEXT,
      created_at TIMESTAMPTZ NOT NULL DEFAULT now()
    );
    CREATE TABLE IF NOT EXISTS likes (
      user_id INT REFERENCES users(id) ON DELETE CASCADE,
      track_id INT REFERENCES tracks(id) ON DELETE CASCADE,
      PRIMARY KEY (user_id, track_id)
    );
    CREATE TABLE IF NOT EXISTS playlists (
      id SERIAL PRIMARY KEY,
      owner_id INT REFERENCES users(id) ON DELETE CASCADE,
      name TEXT NOT NULL
    );
    CREATE TABLE IF NOT EXISTS playlist_tracks (
      playlist_id INT REFERENCES playlists(id) ON DELETE CASCADE,
      track_id INT REFERENCES tracks(id) ON DELETE CASCADE,
      position INT NOT NULL,
      PRIMARY KEY (playlist_id, track_id)
    );
  `);
}

/* ---------- Utilitaires ---------- */
const sha256 = (s) => crypto.createHash("sha256").update(s).digest("hex");
const attempts = new Map(); // limitation simple des tentatives de connexion

function tooMany(key) {
  const now = Date.now();
  const rec = attempts.get(key) || { n: 0, t: now };
  if (now - rec.t > 15 * 60 * 1000) { rec.n = 0; rec.t = now; }
  attempts.set(key, rec);
  return rec.n >= 10;
}
function failed(key) { const r = attempts.get(key) || { n: 0, t: Date.now() }; r.n++; attempts.set(key, r); }

function parseCookies(req) {
  const out = {};
  (req.headers.cookie || "").split(";").forEach((c) => {
    const i = c.indexOf("=");
    if (i > 0) out[c.slice(0, i).trim()] = decodeURIComponent(c.slice(i + 1).trim());
  });
  return out;
}
function setSession(res, token) {
  const maxAge = SESSION_DAYS * 24 * 3600;
  res.setHeader("Set-Cookie", `sid=${token}; HttpOnly; Secure; SameSite=Lax; Path=/; Max-Age=${maxAge}`);
}

/* ---------- TOTP (RFC 6238, compatible Google Authenticator) ---------- */
const B32 = "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567";
function b32encode(buf) {
  let bits = 0, value = 0, out = "";
  for (const b of buf) {
    value = (value << 8) | b; bits += 8;
    while (bits >= 5) { out += B32[(value >>> (bits - 5)) & 31]; bits -= 5; }
  }
  if (bits > 0) out += B32[(value << (5 - bits)) & 31];
  return out;
}
function b32decode(s) {
  let bits = 0, value = 0; const out = [];
  for (const c of s.replace(/=+$/, "").toUpperCase()) {
    const idx = B32.indexOf(c); if (idx < 0) continue;
    value = (value << 5) | idx; bits += 5;
    if (bits >= 8) { out.push((value >>> (bits - 8)) & 255); bits -= 8; }
  }
  return Buffer.from(out);
}
function totpAt(secret, counter) {
  const key = b32decode(secret);
  const buf = Buffer.alloc(8);
  buf.writeBigUInt64BE(BigInt(counter));
  const h = crypto.createHmac("sha1", key).update(buf).digest();
  const o = h[h.length - 1] & 0xf;
  const code = ((h[o] & 0x7f) << 24) | (h[o + 1] << 16) | (h[o + 2] << 8) | h[o + 3];
  return String(code % 1000000).padStart(6, "0");
}
function verifyTotp(secret, code) {
  if (!/^\d{6}$/.test(String(code))) return false;
  const c = Math.floor(Date.now() / 30000);
  for (let w = -1; w <= 1; w++) {
    const expected = totpAt(secret, c + w);
    if (crypto.timingSafeEqual(Buffer.from(expected), Buffer.from(code))) return true;
  }
  return false;
}

/* ---------- Authentification ---------- */
async function currentUser(req) {
  const sid = parseCookies(req).sid;
  if (!sid) return null;
  const { rows } = await pool.query(
    `SELECT u.id, u.email, u.name, u.totp_enabled FROM sessions s JOIN users u ON u.id = s.user_id
     WHERE s.token_hash = $1 AND s.expires_at > now()`, [sha256(sid)]);
  return rows[0] || null;
}
async function requireUser(req, res, next) {
  try {
    const u = await currentUser(req);
    if (!u) return res.status(401).json({ error: "Connexion requise" });
    req.user = u; next();
  } catch (e) { next(e); }
}
async function createSession(res, userId) {
  const token = crypto.randomBytes(32).toString("hex");
  await pool.query(`INSERT INTO sessions (token_hash, user_id, expires_at) VALUES ($1, $2, now() + interval '${SESSION_DAYS} days')`, [sha256(token), userId]);
  setSession(res, token);
}

app.use(express.json({ limit: "10kb" }));
app.use((req, res, next) => {
  res.setHeader("X-Content-Type-Options", "nosniff");
  res.setHeader("X-Frame-Options", "DENY");
  res.setHeader("Referrer-Policy", "same-origin");
  next();
});

/* Inscription : crée le compte et renvoie le secret 2FA à scanner */
app.post("/api/auth/register", async (req, res, next) => {
  try {
    const email = String(req.body.email || "").trim().toLowerCase();
    const name = String(req.body.name || "").trim().slice(0, 60);
    const password = String(req.body.password || "");
    if (!/^\S+@\S+\.\S+$/.test(email)) return res.status(400).json({ error: "Adresse e-mail invalide" });
    if (!name) return res.status(400).json({ error: "Indiquez un nom" });
    if (password.length < 10) return res.status(400).json({ error: "Mot de passe : 10 caractères minimum" });
    const hash = await bcrypt.hash(password, 12);
    const secret = b32encode(crypto.randomBytes(20));
    const { rows } = await pool.query(
      `INSERT INTO users (email, name, password_hash, totp_secret) VALUES ($1, $2, $3, $4)
       ON CONFLICT (email) DO NOTHING RETURNING id`, [email, name, hash, secret]);
    if (!rows[0]) return res.status(409).json({ error: "Un compte existe déjà avec cet e-mail" });
    res.json({
      totpSecret: secret,
      otpauth: `otpauth://totp/Sonora:${encodeURIComponent(email)}?secret=${secret}&issuer=Sonora`,
    });
  } catch (e) { next(e); }
});

/* Confirme la 2FA après inscription, puis ouvre la session */
app.post("/api/auth/register/confirm", async (req, res, next) => {
  try {
    const email = String(req.body.email || "").trim().toLowerCase();
    const { rows } = await pool.query(`SELECT id, totp_secret FROM users WHERE email = $1 AND totp_enabled = FALSE`, [email]);
    const u = rows[0];
    if (!u || !verifyTotp(u.totp_secret, req.body.code)) return res.status(400).json({ error: "Code incorrect" });
    await pool.query(`UPDATE users SET totp_enabled = TRUE WHERE id = $1`, [u.id]);
    await createSession(res, u.id);
    res.json({ ok: true });
  } catch (e) { next(e); }
});

/* Connexion : mot de passe, puis code 2FA */
app.post("/api/auth/login", async (req, res, next) => {
  try {
    const email = String(req.body.email || "").trim().toLowerCase();
    const key = req.ip + ":" + email;
    if (tooMany(key)) return res.status(429).json({ error: "Trop de tentatives, réessayez dans 15 minutes" });
    const { rows } = await pool.query(`SELECT id, password_hash, totp_secret, totp_enabled FROM users WHERE email = $1`, [email]);
    const u = rows[0];
    const ok = u && await bcrypt.compare(String(req.body.password || ""), u.password_hash);
    if (!ok) { failed(key); return res.status(401).json({ error: "E-mail ou mot de passe incorrect" }); }
    if (!u.totp_enabled) return res.json({ step: "register-2fa" });
    // Étape intermédiaire : cookie court, valable seulement pour valider le code 2FA
    const pending = crypto.randomBytes(24).toString("hex");
    await pool.query(`INSERT INTO sessions (token_hash, user_id, expires_at) VALUES ($1, $2, now() + interval '5 minutes')`, ["pending:" + sha256(pending), u.id]);
    res.setHeader("Set-Cookie", `pending=${pending}; HttpOnly; Secure; SameSite=Lax; Path=/api/auth; Max-Age=300`);
    res.json({ step: "2fa" });
  } catch (e) { next(e); }
});

app.post("/api/auth/2fa", async (req, res, next) => {
  try {
    const pending = parseCookies(req).pending;
    if (!pending) return res.status(401).json({ error: "Reconnectez-vous" });
    const { rows } = await pool.query(
      `SELECT u.id, u.totp_secret FROM sessions s JOIN users u ON u.id = s.user_id
       WHERE s.token_hash = $1 AND s.expires_at > now()`, ["pending:" + sha256(pending)]);
    const u = rows[0];
    const key = "2fa:" + (u ? u.id : req.ip);
    if (tooMany(key)) return res.status(429).json({ error: "Trop de tentatives, réessayez plus tard" });
    if (!u || !verifyTotp(u.totp_secret, req.body.code)) { failed(key); return res.status(400).json({ error: "Code incorrect" }); }
    await pool.query(`DELETE FROM sessions WHERE token_hash = $1`, ["pending:" + sha256(pending)]);
    await createSession(res, u.id);
    res.json({ ok: true });
  } catch (e) { next(e); }
});

app.post("/api/auth/logout", async (req, res, next) => {
  try {
    const sid = parseCookies(req).sid;
    if (sid) await pool.query(`DELETE FROM sessions WHERE token_hash = $1`, [sha256(sid)]);
    res.setHeader("Set-Cookie", "sid=; HttpOnly; Secure; SameSite=Lax; Path=/; Max-Age=0");
    res.json({ ok: true });
  } catch (e) { next(e); }
});

app.get("/api/me", requireUser, (req, res) => res.json(req.user));

/* ---------- Musiques ---------- */
// Recherche parmi les titres de tous les utilisateurs
app.get("/api/tracks", requireUser, async (req, res, next) => {
  try {
    const q = `%${String(req.query.q || "").trim().slice(0, 100)}%`;
    const { rows } = await pool.query(
      `SELECT t.id, t.owner_id, t.title, t.artist, t.album, t.description, t.created_at,
              (t.cover IS NOT NULL) AS has_cover, u.name AS owner_name,
              (l.user_id IS NOT NULL) AS liked
       FROM tracks t JOIN users u ON u.id = t.owner_id
       LEFT JOIN likes l ON l.track_id = t.id AND l.user_id = $1
       WHERE t.title ILIKE $2 OR t.artist ILIKE $2 OR t.album ILIKE $2 OR u.name ILIKE $2
       ORDER BY t.created_at DESC LIMIT 200`, [req.user.id, q]);
    res.json(rows);
  } catch (e) { next(e); }
});

// Import : le corps de la requête est le fichier audio brut
app.post("/api/tracks", requireUser, express.raw({ type: "audio/*", limit: MAX_AUDIO }), async (req, res, next) => {
  try {
    if (!req.body || !req.body.length) return res.status(400).json({ error: "Fichier vide ou trop lourd (15 Mo max)" });
    const title = String(req.query.title || "").trim().slice(0, 120) || "Sans titre";
    const artist = String(req.query.artist || "").trim().slice(0, 120) || req.user.name;
    const album = String(req.query.album || "").trim().slice(0, 120);
    const description = String(req.query.description || "").trim().slice(0, 1000);
    const { rows } = await pool.query(
      `INSERT INTO tracks (owner_id, title, artist, album, description, mime, audio)
       VALUES ($1, $2, $3, $4, $5, $6, $7) RETURNING id`,
      [req.user.id, title, artist, album, description, req.headers["content-type"], req.body]);
    res.status(201).json({ id: rows[0].id });
  } catch (e) { next(e); }
});

app.get("/api/tracks/:id/audio", requireUser, async (req, res, next) => {
  try {
    const { rows } = await pool.query(`SELECT mime, audio FROM tracks WHERE id = $1`, [req.params.id]);
    if (!rows[0]) return res.status(404).end();
    res.setHeader("Content-Type", rows[0].mime);
    res.setHeader("Accept-Ranges", "bytes");
    res.setHeader("Cache-Control", "private, max-age=3600");
    res.end(rows[0].audio);
  } catch (e) { next(e); }
});

app.post("/api/tracks/:id/cover", requireUser, express.raw({ type: "image/*", limit: 3 * 1024 * 1024 }), async (req, res, next) => {
  try {
    const { rowCount } = await pool.query(
      `UPDATE tracks SET cover = $1, cover_mime = $2 WHERE id = $3 AND owner_id = $4`,
      [req.body, req.headers["content-type"], req.params.id, req.user.id]);
    if (!rowCount) return res.status(403).json({ error: "Action non autorisée" });
    res.json({ ok: true });
  } catch (e) { next(e); }
});

app.get("/api/tracks/:id/cover", requireUser, async (req, res, next) => {
  try {
    const { rows } = await pool.query(`SELECT cover, cover_mime FROM tracks WHERE id = $1`, [req.params.id]);
    if (!rows[0] || !rows[0].cover) return res.status(404).end();
    res.setHeader("Content-Type", rows[0].cover_mime);
    res.setHeader("Cache-Control", "private, max-age=3600");
    res.end(rows[0].cover);
  } catch (e) { next(e); }
});

// Modification : réservée au propriétaire
app.patch("/api/tracks/:id", requireUser, async (req, res, next) => {
  try {
    const b = req.body;
    const { rowCount } = await pool.query(
      `UPDATE tracks SET title = COALESCE($1, title), artist = COALESCE($2, artist),
         album = COALESCE($3, album), description = COALESCE($4, description)
       WHERE id = $5 AND owner_id = $6`,
      [b.title ? String(b.title).slice(0, 120) : null, b.artist ? String(b.artist).slice(0, 120) : null,
       b.album != null ? String(b.album).slice(0, 120) : null, b.description != null ? String(b.description).slice(0, 1000) : null,
       req.params.id, req.user.id]);
    if (!rowCount) return res.status(403).json({ error: "Action non autorisée" });
    res.json({ ok: true });
  } catch (e) { next(e); }
});

app.delete("/api/tracks/:id", requireUser, async (req, res, next) => {
  try {
    const { rowCount } = await pool.query(`DELETE FROM tracks WHERE id = $1 AND owner_id = $2`, [req.params.id, req.user.id]);
    if (!rowCount) return res.status(403).json({ error: "Action non autorisée" });
    res.json({ ok: true });
  } catch (e) { next(e); }
});

/* ---------- Likes (idempotents : un double envoi ne crée pas de doublon) ---------- */
app.put("/api/likes/:trackId", requireUser, async (req, res, next) => {
  try {
    await pool.query(`INSERT INTO likes (user_id, track_id) VALUES ($1, $2) ON CONFLICT DO NOTHING`, [req.user.id, req.params.trackId]);
    res.json({ ok: true });
  } catch (e) { next(e); }
});
app.delete("/api/likes/:trackId", requireUser, async (req, res, next) => {
  try {
    await pool.query(`DELETE FROM likes WHERE user_id = $1 AND track_id = $2`, [req.user.id, req.params.trackId]);
    res.json({ ok: true });
  } catch (e) { next(e); }
});

/* ---------- Playlists ---------- */
app.get("/api/playlists", requireUser, async (req, res, next) => {
  try {
    const { rows } = await pool.query(
      `SELECT p.id, p.name, COUNT(pt.track_id)::int AS count FROM playlists p
       LEFT JOIN playlist_tracks pt ON pt.playlist_id = p.id
       WHERE p.owner_id = $1 GROUP BY p.id ORDER BY p.id`, [req.user.id]);
    res.json(rows);
  } catch (e) { next(e); }
});
app.post("/api/playlists", requireUser, async (req, res, next) => {
  try {
    const name = String(req.body.name || "").trim().slice(0, 60) || "Ma playlist";
    const { rows } = await pool.query(`INSERT INTO playlists (owner_id, name) VALUES ($1, $2) RETURNING id, name`, [req.user.id, name]);
    res.status(201).json(rows[0]);
  } catch (e) { next(e); }
});
app.get("/api/playlists/:id", requireUser, async (req, res, next) => {
  try {
    const { rows: pl } = await pool.query(`SELECT id, name FROM playlists WHERE id = $1 AND owner_id = $2`, [req.params.id, req.user.id]);
    if (!pl[0]) return res.status(404).json({ error: "Playlist introuvable" });
    const { rows } = await pool.query(
      `SELECT t.id, t.title, t.artist, t.album FROM playlist_tracks pt JOIN tracks t ON t.id = pt.track_id
       WHERE pt.playlist_id = $1 ORDER BY pt.position`, [req.params.id]);
    res.json({ ...pl[0], tracks: rows });
  } catch (e) { next(e); }
});
app.put("/api/playlists/:id/tracks/:trackId", requireUser, async (req, res, next) => {
  try {
    const own = await pool.query(`SELECT 1 FROM playlists WHERE id = $1 AND owner_id = $2`, [req.params.id, req.user.id]);
    if (!own.rowCount) return res.status(403).json({ error: "Action non autorisée" });
    await pool.query(
      `INSERT INTO playlist_tracks (playlist_id, track_id, position)
       VALUES ($1, $2, (SELECT COALESCE(MAX(position), 0) + 1 FROM playlist_tracks WHERE playlist_id = $1))
       ON CONFLICT DO NOTHING`, [req.params.id, req.params.trackId]);
    res.json({ ok: true });
  } catch (e) { next(e); }
});
app.delete("/api/playlists/:id", requireUser, async (req, res, next) => {
  try {
    const { rowCount } = await pool.query(`DELETE FROM playlists WHERE id = $1 AND owner_id = $2`, [req.params.id, req.user.id]);
    if (!rowCount) return res.status(403).json({ error: "Action non autorisée" });
    res.json({ ok: true });
  } catch (e) { next(e); }
});

/* ---------- Interface et erreurs ---------- */
app.use(express.static(path.join(__dirname, "public")));
app.use((req, res) => res.status(404).json({ error: "Introuvable" }));
app.use((err, req, res, next) => {
  console.error(err);
  if (res.headersSent) return;
  res.status(err.status || 500).json({ error: err.status === 413 ? "Fichier trop lourd" : "Erreur serveur, réessayez" });
});

migrate()
  .then(() => app.listen(PORT, () => console.log("Sonora écoute sur le port " + PORT)))
  .catch((e) => { console.error("Migration impossible", e); process.exit(1); });
