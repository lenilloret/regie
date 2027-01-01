// Bluetooth Mesh minimal pour navigateur (Web Bluetooth) : appairage, configuration, commandes « Lq ».
// Écrit d'après la spécification Bluetooth Mesh Profile 1.0.1. Les commandes propres aux lampes (Lq)
// viennent de la documentation de poncho-dlv/klixa-lan-devices (licence Apache 2.0).
'use strict';
const Mesh = (() => {
const cat = (...a) => { const l = a.map(x => x instanceof Uint8Array ? x : Uint8Array.from(x)), o = new Uint8Array(l.reduce((n, x) => n + x.length, 0)); let i = 0; for (const x of l) { o.set(x, i); i += x.length; } return o; };
const hex = b => [...b].map(x => x.toString(16).padStart(2, '0')).join('');
const unhex = s => Uint8Array.from((s.match(/../g) || []).map(x => parseInt(x, 16)));
const asc = s => Uint8Array.from(s, c => c.charCodeAt(0));
const be = (v, n) => { const o = new Uint8Array(n); for (let i = n - 1; i >= 0; i--) { o[i] = v % 256; v = Math.floor(v / 256); } return o; };
const num = b => b.reduce((n, x) => n * 256 + x, 0);
const eq = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
const Z16 = new Uint8Array(16);
const rnd = n => crypto.getRandomValues(new Uint8Array(n));

/* AES-128, un bloc (WebCrypto n'offre ni ECB ni CCM) */
const SB = new Uint8Array(256);
{ let p = 1, q = 1; do { p ^= (p << 1) ^ (p & 128 ? 0x11b : 0); p &= 255; q ^= q << 1; q ^= q << 2; q ^= q << 4; q &= 255; if (q & 128) q ^= 9; const r = (q << 8 | q); SB[p] = (q ^ (r >> 7) ^ (r >> 6) ^ (r >> 5) ^ (r >> 4) ^ 0x63) & 255; } while (p !== 1); SB[0] = 0x63; }
const x2 = a => ((a << 1) ^ (a & 128 ? 0x1b : 0)) & 255;
function aes(key, block) {
  const w = [...key]; let rc = 1;
  for (let i = 16; i < 176; i += 4) {
    let t = w.slice(i - 4, i);
    if (i % 16 === 0) { t = [SB[t[1]] ^ rc, SB[t[2]], SB[t[3]], SB[t[0]]]; rc = x2(rc); }
    for (let j = 0; j < 4; j++) w.push(w[i - 16 + j] ^ t[j]);
  }
  let s = [...block].map((b, i) => b ^ w[i]);
  for (let r = 1; r <= 10; r++) {
    const t = s.map((_, i) => SB[s[(i + 4 * (i % 4)) % 16]]);
    s = r === 10 ? t : t.map((_, i) => { const c = i & 12, a = t[i], n = t[c | (i + 1) & 3]; return a ^ t[c] ^ t[c | 1] ^ t[c | 2] ^ t[c | 3] ^ x2(a ^ n); });
    s = s.map((b, i) => b ^ w[r * 16 + i]);
  }
  return Uint8Array.from(s);
}
const xor = (a, b) => a.map((x, i) => x ^ b[i]);
function cmac(key, m) {
  const dbl = b => { const o = new Uint8Array(16); for (let i = 0; i < 16; i++) o[i] = b[i] << 1 | (b[i + 1] || 0) >> 7; if (b[0] & 128) o[15] ^= 0x87; return o; };
  const k1 = dbl(aes(key, Z16)), n = Math.max(1, Math.ceil(m.length / 16)), rest = m.slice((n - 1) * 16);
  const last = rest.length === 16 ? xor(rest, k1) : xor(cat(rest, [128], new Uint8Array(15 - rest.length)), dbl(k1));
  let x = Z16; for (let i = 0; i < n - 1; i++) x = aes(key, xor(x, m.slice(i * 16, i * 16 + 16)));
  return aes(key, xor(x, last));
}
function ccm(key, nonce, data, mic, open) {
  const ctr = i => aes(key, cat([1], nonce, be(i, 2))), n = open ? data.length - mic : data.length;
  if (n < 0) throw Error('message trop court');
  const body = data.slice(0, n), out = body.map((b, i) => 0 | b);
  for (let i = 0; i < n; i += 16) { const k = ctr(i / 16 + 1); for (let j = i; j < Math.min(n, i + 16); j++) out[j] = body[j] ^ k[j - i]; }
  const plain = open ? out : body;
  let x = aes(key, cat([(mic - 2) / 2 << 3 | 1], nonce, be(n, 2)));
  for (let i = 0; i < n; i += 16) { const c = new Uint8Array(16); c.set(plain.slice(i, i + 16)); x = aes(key, xor(x, c)); }
  const tag = xor(x, ctr(0)).slice(0, mic);
  if (open && !eq(tag, data.slice(n))) throw Error('authentification refusée');
  return open ? out : cat(out, tag);
}
const s1 = m => cmac(Z16, m), k1 = (n, salt, p) => cmac(cmac(salt, n), p);
function k2(n) { const t = cmac(s1(asc('smk2')), n), a = cmac(t, Uint8Array.of(0, 1)), b = cmac(t, cat(a, [0, 2])), c = cmac(t, cat(b, [0, 3])); return { nid: a[15] & 127, enc: b, priv: c }; }
const k3 = n => cmac(cmac(s1(asc('smk3')), n), asc('id64\x01')).slice(8);
const k4 = n => cmac(cmac(s1(asc('smk4')), n), asc('id6\x01'))[15] & 63;
const netKeys = k => ({ ...k2(k), id: k3(k), beacon: k1(k, s1(asc('nkbk')), asc('id128\x01')) });

/* Couche réseau */
const nNonce = (proxy, ctlttl, seq, src, iv) => cat([proxy ? 3 : 0, proxy ? 0 : ctlttl], be(seq, 3), be(src, 2), [0, 0], be(iv, 4));
const pecb = (k, iv, body) => aes(k.priv, cat(new Uint8Array(5), be(iv, 4), body.slice(0, 7)));
function encNet(k, { ctl = 0, ttl = 5, seq, src, dst, iv, pdu, proxy }) {
  const h = (ctl ? 128 : 0) | ttl, body = ccm(k.enc, nNonce(proxy, h, seq, src, iv), cat(be(dst, 2), pdu), ctl ? 8 : 4);
  return cat([(iv & 1) << 7 | k.nid], xor(cat([h], be(seq, 3), be(src, 2)), pecb(k, iv, body)), body);
}
function decNet(k, p, ivNow, proxy) {
  if ((p[0] & 127) !== k.nid || p.length < 14) return null;
  const iv = (ivNow & 1) === p[0] >> 7 ? ivNow : ivNow - 1; if (iv < 0) return null;
  const body = p.slice(7), h = xor(p.slice(1, 7), pecb(k, iv, body)), ctl = h[0] >> 7, seq = num(h.slice(1, 4)), src = num(h.slice(4));
  try { const m = ccm(k.enc, nNonce(proxy, h[0], seq, src, iv), body, ctl ? 8 : 4, true); return { ctl, ttl: h[0] & 127, seq, src, dst: num(m.slice(0, 2)), pdu: m.slice(2), iv }; } catch { return null; }
}
/* Couche transport */
const aNonce = (dev, szmic, seq, src, dst, iv) => cat([dev ? 2 : 1, szmic ? 128 : 0], be(seq, 3), be(src, 2), be(dst, 2), be(iv, 4));
const segment = (hdr, seq, u) => { const z = seq & 0x1fff, n = Math.ceil(u.length / 12) - 1; return Array.from({ length: n + 1 }, (_, o) => cat([128 | hdr], be(z << 10 | o << 5 | n, 3), u.slice(o * 12, o * 12 + 12))); };
const segHead = p => { const v = num(p.slice(1, 4)); return { hdr: p[0] & 127, szmic: v >> 23, zero: v >> 10 & 0x1fff, o: v >> 5 & 31, n: v & 31, part: p.slice(4) }; };
const segAck = (zero, mask) => cat([0], be((zero & 0x1fff) << 2, 2), be(mask, 4));

/* Appairage : dérivations communes */
function provKeys(secret, inputs, rP, rD) {
  const salt = s1(inputs), ck = k1(secret, salt, asc('prck')), r = { salt, ck, conf: x => cmac(ck, cat(x, Z16)) };
  if (rP && rD) { const ps = s1(cat(salt, rP, rD)); Object.assign(r, { sk: k1(secret, ps, asc('prsk')), nonce: k1(secret, ps, asc('prsn')).slice(3), dev: k1(secret, ps, asc('prdk')) }); }
  return r;
}
async function ecdh() {
  const c = { name: 'ECDH', namedCurve: 'P-256' }, kp = await crypto.subtle.generateKey(c, false, ['deriveBits']);
  return { pub: new Uint8Array(await crypto.subtle.exportKey('raw', kp.publicKey)).slice(1),
    secret: async peer => new Uint8Array(await crypto.subtle.deriveBits({ name: 'ECDH', public: await crypto.subtle.importKey('raw', cat([4], peer), c, false, []) }, kp.privateKey, 256)) };
}
/* Découpage GATT : 20 octets, taille acceptée partout */
const frags = (type, d) => { if (d.length <= 19) return [cat([type], d)]; const o = []; for (let i = 0; i < d.length; i += 19) o.push(cat([(i === 0 ? 64 : i + 19 >= d.length ? 192 : 128) | type], d.slice(i, i + 19))); return o; };
const joiner = cb => { let b = null, ty = -1; return v => { const s = v[0] >> 6, t = v[0] & 63, d = v.slice(1); if (s === 0) return cb(t, d); if (s === 1) { b = d; ty = t; return; } if (!b || ty !== t) { b = null; return; } b = cat(b, d); if (s === 3) { const x = b; b = null; cb(t, x); } }; };

/* Commandes des lampes */
const clamp = (v, a, b) => Math.min(b, Math.max(a, Math.round(v)));
const lq = (op, ...p) => cat([0x24, op, p.length, p.reduce((a, b) => a ^ b, 0)], p);
const Cmd = {
  on: () => lq(0x42, 0xfe, 0), off: () => lq(0x42, 0xfc, 0),
  level: v => lq(0x42, 0, clamp(v, 0, 100)),
  cct: (k, i, gm = 0) => { k = clamp(k, 1000, 20000); return lq(0x34, k >> 8, k & 255, clamp(i, 0, 100), (clamp(gm, -10, 10) + 10) * 5); },
  hsi: (h, s, i) => { h = clamp(h, 0, 360); return lq(0x33, h >> 8, h & 255, clamp(s, 0, 100), clamp(i, 0, 100)); },
  status: () => Uint8Array.of(0x24, 0x43), version: () => Uint8Array.of(0x24, 0x32), battery: () => Uint8Array.of(0x24, 0x31),
};
// Aputure et amaran (réseau Sidus) : un seul octet d'en-tête, 0x26, puis dix octets, somme de contrôle en tête et nature de l'ordre en queue.
// Format établi par wesbos/amaran-BLE-control et clwill/amble-home (licence MIT), jamais encore vérifié ici sur une vraie lampe.
const tk = (...p) => { const o = cat(new Uint8Array(10 - p.length), p); o[0] = o.reduce((a, b) => a + b, 0) & 255; return cat([0x26], o); };
const mille = i => clamp(i * 10, 0, 1000);
const Tk = {
  on: () => tk(1, 0x8c), off: () => tk(0, 0x8c), status: () => tk(0x0e),
  level: i => { const v = mille(i); return tk((v & 3) << 6, v >> 2, 0x8f); },
  cct: (k, i, gm = 0) => { const v = mille(i), t = clamp(k / 10, 80, 2000), h = t > 1000, x = h ? t - 1000 : t, g = clamp(gm, -10, 10) + 10; return tk((g & 7) << 5 | (h ? 4 : 0), g >> 3 | (x & 15) << 4, x >> 4 | (v & 3) << 6, v >> 2, 0x82); },
  hsi: (h, s, i) => { const v = mille(i); h = clamp(h, 0, 360); s = clamp(s, 0, 100); return tk((s & 3) << 6, (h & 7) << 5 | s >> 2, h >> 3 | (v & 3) << 6, v >> 2, 0x81); },
  // État annoncé par la lampe, ou null si ce n'en est pas un.
  lit: a => { const p = a[0] === 0x26 && a.length === 11 ? a.slice(1) : a[0] === 0xe6 && a.length === 13 ? a.slice(3) : null; if (!p || (p.slice(1).reduce((x, y) => x + y, 0) & 255) !== p[0]) return null;
    const m = p[9] & 127, i = (p[8] << 2 | p[7] >> 6) / 10, on = !!(p[1] & 1);
    return m === 2 ? { on, i, k: ((p[7] & 63) << 4 | p[6] >> 4) * 10 + (p[5] & 4 ? 10000 : 0), gm: ((p[6] & 15) << 3 | p[5] >> 5) - 10 } : m === 1 ? { on, i, h: (p[7] & 63) << 3 | p[6] >> 5, s: (p[6] & 31) << 2 | p[5] >> 6 } : null; },
};
// Neewer : Bluetooth simple, sans appairage. Chaque ordre part seul, sans réponse à attendre : 0x78, nature, longueur, valeurs, somme.
// Formes relevées par keefo/NeewerLite et taburineagle/NeewerLite-Python (licence MIT), jamais encore vérifiées ici sur une vraie lampe.
const NW = { svc: '69400001-b5a3-f393-e0a9-e50e24dcca99', ecrit: '69400002-b5a3-f393-e0a9-e50e24dcca99', dit: '69400003-b5a3-f393-e0a9-e50e24dcca99' };
const nw = (tag, ...p) => { const o = [0x78, tag, p.length, ...p]; return Uint8Array.from([...o, o.reduce((a, b) => a + b, 0) & 255]); };
const Nw = ({ k = [3200, 5600], long = false } = {}) => ({
  on: () => nw(0x81, 1), off: () => nw(0x81, 2), lire: () => nw(0x84),
  cct: (t, i, gm = 0) => { const v = clamp(i, 0, 100), c = clamp(clamp(t, k[0], k[1]) / 100, 0, 255); return long ? cat(nw(0x82, v), nw(0x83, c)) : nw(0x87, v, c, (clamp(gm, -10, 10) + 10) * 5, 0, 0); },
  hsi: (h, s, i) => { h = clamp(h, 0, 360); return nw(0x86, h & 255, h >> 8, clamp(s, 0, 100), clamp(i, 0, 100)); },
});
const VENDOR = '03f6:1000', TELINK = '0211:';
// L'ordre SmallRig existe sous deux écritures : courte (0x24) et complète, avec le numéro du constructeur.
const LONGUE = [0xe4, 0xf6, 3], enLong = a => cat(LONGUE, a.slice(1)), enCourt = p => LONGUE.every((b, i) => p[i] === b) ? cat([0x24], p.slice(3)) : p;

const sleep = ms => new Promise(r => setTimeout(r, ms));
const limit = (p, ms, m) => { let t; return Promise.race([p, new Promise((_, r) => t = setTimeout(() => r(Error(m)), ms))]).finally(() => clearTimeout(t)); };
const ME = 1;

/** Notre réseau : clés, compteur et lampes, communs à toutes les liaisons.
 *  store : { load(): object|null, save(object) }. */
class Net {
  constructor(store) {
    this.store = store;
    this.s = this.read() || { net: hex(rnd(16)), app: hex(rnd(16)), iv: 0, seq: 0, top: 0, next: 2, nodes: [] };
    this.s.seq = this.s.top; // après un rechargement, on repart au-dessus de tout numéro déjà émis
    this.k = netKeys(unhex(this.s.net)); this.app = unhex(this.s.app); this.aid = k4(this.app);
  }
  read() { const d = this.store.load(); if (d && !d.nodes) { d.nodes = d.node ? [d.node] : []; delete d.node; } return d; } // ancien format : une seule lampe
  save() { this.refresh(); this.store.save(this.s); } // jamais d'écriture à l'aveugle : un vieil onglet effacerait les lampes ajoutées ailleurs
  forget(addr) { this.refresh(); this.s.nodes = this.s.nodes.filter(n => n.addr !== addr); (this.s.gone ||= []).push(addr); this.store.save(this.s); }
  // Une autre page a pu avancer le compteur, ajouter ou retirer une lampe : on repart de ce qui est enregistré.
  refresh() {
    const d = this.read(), s = this.s; if (!d || d.net !== s.net) return;
    if (d.iv > s.iv || d.iv === s.iv && d.top > s.top) { s.iv = d.iv; s.seq = s.top = d.top; }
    for (const n of d.nodes) { const x = s.nodes.find(x => x.addr === n.addr); if (!x) s.nodes.push(n); else if (n.ok && !x.ok) Object.assign(x, n); }
    s.gone = [...new Set([...(s.gone || []), ...(d.gone || [])])]; s.nodes = s.nodes.filter(n => !s.gone.includes(n.addr));
    s.next = Math.max(s.next, d.next);
  }
  seq() {
    const s = this.s;
    if (s.seq >= s.top) { this.refresh(); s.top = s.seq + 64; this.store.save(s); }
    if (s.seq > 0xfffff0) throw Error('compteur épuisé, réinitialise la lampe'); return s.seq++;
  }
}
// Une seule liaison à la fois par lampe physique. Une tentative remplacée n'a plus le droit de couper la suivante.
const owner = new WeakMap();
// Bluefy (iPhone, iPad) ne comprend pas les identifiants écrits en nombres, et ses erreurs sont parfois un simple chiffre, sans texte.
const long = n => typeof n === 'number' ? n.toString(16).padStart(8, '0') + '-0000-1000-8000-00805f9b34fb' : n;
const asErr = (e, quoi = 'erreur') => e instanceof Error ? e : e && typeof e === 'object' && e.message ? Object.assign(Error(e.message), { name: e.name || 'Error' }) : Error(`${quoi} (${typeof e === 'object' ? JSON.stringify(e) : String(e)})`);
// Abandonne toute tentative en cours sur cette lampe (sinon la fenêtre de choix de Chrome peut rester bloquée).
const halt = device => { const c = owner.get(device); owner.delete(device); device.gatt.disconnect(); c?.end?.(); };
// Bluefy : un seul envoi à la fois, toutes lampes confondues, avec une respiration entre deux. Un envoi refusé est retenté avant de
// conclure, et un envoi jamais confirmé n'est pas une panne : la lampe accuse elle-même les messages, qui repartent s'il en manque.
// Plusieurs allures de connexion, de la plus vive à la plus patiente : chaque échec passe à la suivante, celle qui marche est gardée.
const ALLURES = [{ pas: 120, abo: 900 }, { pas: 500, abo: 2000 }, { pas: 500, abo: 3500, deux: true }];
const allure = () => ALLURES[Client.allure % ALLURES.length], suivante = () => { Client.allure = (Client.allure + 1) % ALLURES.length; };
// Une réponse peut arriver en vue, en tampon, en liste de nombres ou en texte (base64 ou hexadécimal) selon le navigateur.
const octets = v => v == null ? null : ArrayBuffer.isView(v) ? new Uint8Array(v.buffer, v.byteOffset, v.byteLength).slice() : Object.prototype.toString.call(v) === '[object ArrayBuffer]' ? new Uint8Array(v).slice()
  : typeof v === 'string' ? (/^([0-9a-f]{2})+$/i.test(v) ? unhex(v.toLowerCase()) : Uint8Array.from(atob(v), c => c.charCodeAt(0))) : v.buffer ? new Uint8Array(v.buffer, v.byteOffset || 0, v.byteLength ?? v.buffer.byteLength).slice() : Uint8Array.from(Array.isArray(v) ? v : Object.values(v));
const suivi = { brut: '', recus: 0, envois: 0, refus: 0, tard: 0, ok: 0, max: 0, motif: '' }; let file = Promise.resolve();
const posement = (c, tx, f) => { const p = file.then(async () => {
  for (let n = 1; ; n++) {
    if (!c.on) throw Error('lampe déconnectée'); const t = performance.now(); suivi.envois++;
    try {
      const w = tx.writeValueWithoutResponse && (!!(n % 2) !== Client.envers || !tx.writeValue) ? tx.writeValueWithoutResponse(f) : tx.writeValue(f);
      const r = await Promise.race([Promise.resolve(w).then(() => 1), sleep(!suivi.ok && suivi.tard > 2 ? 40 : 300).then(() => 0)]);
      if (r) suivi.ok++; else suivi.tard++; suivi.max = Math.max(suivi.max, Math.round(performance.now() - t)); await sleep(12); return;
    } catch (x) { const e = asErr(x, 'envoi refusé'); suivi.refus++; suivi.motif = e.message; if (n > 7) throw e; await sleep(30 * n); }
  } }); file = p.catch(() => {}); return p; };
/** Liaison avec une lampe. Le journal ne contient jamais de clé. */
class Client {
  constructor({ store, net, addr, log = () => {}, onState = () => {}, pause = 1 }) {
    this.net = net || new Net(store); Object.assign(this, { log, onState, pause });
    this.a = addr ?? (net ? null : this.s.nodes[0]?.addr ?? null);
    this.gatt = null; this.waits = new Set(); this.q = Promise.resolve();
  }
  get s() { return this.net.s; }
  get me() { return this.s.me || ME; } // adresse d'émetteur : une par appareil
  get k() { return this.net.k; }
  get app() { return this.net.app; }
  get aid() { return this.net.aid; }
  get node() { return this.s.nodes.find(n => n.addr === this.a) || null; }
  get online() { return !!this.gatt?.on; }
  get tk() { return this.node?.proto === 'tk'; } // amaran et Aputure
  get nw() { return this.node?.proto === 'nw'; } // Neewer
  save() { this.net.save(); }
  seq() { return this.net.seq(); }
  remove() { this.net.forget(this.a); this.a = null; }

  /* Liaison GATT */
  static sidus = () => false; // dit si un nom annoncé est celui d'une amaran ou d'une Aputure
  static uuid = n => n; static doux = false; static allure = 0; static envers = false; static etape = () => {}; static suivi = suivi;
  async open(device, svc, i, o, onPdu, brut) {
    let g; const c = { on: false }, mine = () => { if (owner.get(device) !== c) throw Error('tentative remplacée'); }, prev = owner.get(device);
    owner.set(device, c); let step = 'connexion';
    try {
      if (prev) { prev.on = false; device.gatt.disconnect(); prev.end?.(); await sleep(600 * this.pause); mine(); }
      const pas = async (n, t) => { if (Client.doux) { Client.etape(n, t); await sleep(allure().pas * this.pause); mine(); } };
      await pas(1, 'liaison'); g = await limit(device.gatt.connect(), 10000, 'connexion sans réponse'); mine(); this.reached = true; step = 'service'; await pas(2, 'recherche du service');
      const s = await limit(g.getPrimaryService(Client.uuid(svc)), 10000, 'service sans réponse');
      step = 'caractéristiques'; await pas(3, 'ouverture des canaux');
      let tx = await limit(s.getCharacteristic(Client.uuid(i)), 8000, 'caractéristique sans réponse'), rx = await limit(s.getCharacteristic(Client.uuid(o)), 8000, 'caractéristique sans réponse'); const j = brut ? onPdu : joiner(onPdu); step = 'notifications';
      // Le même message peut arriver par plusieurs objets : le premier qui parle est gardé, les autres sont ignorés.
      let source = null, annonces = false; const oreilles = [];
      const entre = (o, v) => {
        if (source && o !== source) return; suivi.recus++; c.recus = (c.recus || 0) + 1; let b = null; try { b = octets(v); } catch {}
        if (Client.doux && c.recus <= 3) { suivi.brut = b ? hex(b) : 'illisible ' + Object.prototype.toString.call(v) + ' ' + typeof v; this.log('Reçu : ' + suivi.brut.slice(0, 60)); }
        if (b?.length) { source = o; j(b); } };
      const ecoute = o => { const h = e => { annonces = true; const v = e?.target?.value ?? e?.detail?.value ?? o.value; const r = oreilles.find(r => r.o === o); if (r) r.vu = o.value; entre(o, v); }; o.addEventListener('characteristicvaluechanged', h); const r = oreilles.find(r => r.o === o); if (r) { try { o.removeEventListener('characteristicvaluechanged', r.h); } catch {} r.h = h; } else oreilles.push({ o, h, vu: o.value }); };
      ecoute(rx);
      // Certains navigateurs changent la valeur sans prévenir : on regarde aussi de nous-mêmes.
      const guet = Client.doux ? setInterval(() => { if (!annonces) for (const r of oreilles) if (r.o.value && r.o.value !== r.vu) { r.vu = r.o.value; if (!source) this.log('Valeur changée sans annonce.'); entre(r.o, r.vu); } }, 8) : 0;
      const lost = e => {
        // Une annonce de coupure en retard, venue de la liaison précédente : si la lampe est toujours là, on l'ignore.
        if (Client.doux && e?.type && device.gatt.connected) { this.log('Annonce de coupure mise en doute : la lampe se dit toujours reliée.'); setTimeout(() => { if (owner.get(device) === c && !device.gatt.connected) lost(); }, 300); return; }
        if (Client.doux && e?.type && c.on) this.log('Coupure annoncée par l’appareil.');
        c.on = false; clearInterval(guet); for (const r of oreilles) try { r.o.removeEventListener('characteristicvaluechanged', r.h); } catch {} device.removeEventListener('gattserverdisconnected', lost); if (owner.get(device) === c) owner.delete(device); c.lost?.(); }; c.end = lost;
      device.addEventListener('gattserverdisconnected', lost);
      await pas(4, 'abonnement aux réponses'); const abo = await limit(rx.startNotifications(), 8000, 'notifications refusées').catch(e => { if (brut) return null; throw e; }); mine();
      if (Client.doux) { if (abo && abo !== rx && abo.addEventListener) ecoute(abo); await sleep(allure().abo * this.pause); if (allure().deux) { await limit(rx.startNotifications(), 8000, 'notifications refusées').catch(() => {}); await sleep(500 * this.pause); } mine(); } // Bluefy répond « abonné » avant de l'être vraiment
      c.on = true;
      c.write = async (t, d) => { for (const f of brut ? [d] : frags(t, d)) { if (!c.on) throw Error('lampe déconnectée'); if (Client.doux) { await posement(c, tx, f); continue; } await limit(brut && tx.properties && !tx.properties.writeWithoutResponse && tx.writeValueWithResponse ? tx.writeValueWithResponse(f) : tx.writeValueWithoutResponse ? tx.writeValueWithoutResponse(f) : tx.writeValue(f), 4000, 'liaison bloquée').catch(e => { throw asErr(e, 'envoi refusé'); }); } };
      // Liaison ouverte mais muette : on se réabonne et on change de façon d'écrire, sans raccrocher.
      c.tour = 0; c.secoue = async () => {
        const n = ++c.tour, neuf = async u => { if (n === 2) { const l = await limit((async () => s.getCharacteristics())(), 4000, 'liste sans réponse').catch(() => []); const x = [...(l || [])].find(x => parseInt(String(x.uuid).replace(/^0x/i, '').slice(0, 8), 16) === u); if (x) return x; } return limit(s.getCharacteristic(Client.uuid(u)), 4000, 'caractéristique sans réponse'); };
        Client.envers = !Client.envers; this.log(`Rien reçu : ${['', 'nouvel abonnement', 'canaux rouverts par la liste'][n] || 'nouvel essai'}, écriture ${Client.envers ? 'B' : 'A'}.`);
        try { if (n > 1) { await limit(rx.stopNotifications?.() ?? Promise.resolve(), 2000, 'arrêt sans réponse').catch(() => {}); tx = await neuf(i); rx = await neuf(o); } const a = await limit(rx.startNotifications(), 4000, 'notifications refusées'); ecoute(rx); if (a && a !== rx && a.addEventListener) ecoute(a); } catch (x) { this.log('Abonnement : ' + asErr(x, 'refus').message); }
        await sleep(700 * this.pause); mine(); };
      c.bilan = () => { const p = x => { try { return Object.keys(Object.getPrototypeOf(x.properties || {})).concat(Object.keys(x.properties || {})).filter((k, i, a) => x.properties[k] === true && a.indexOf(k) === i).join('+') || '?'; } catch { return '?'; } }; return ` ${suivi.recus ? suivi.recus + ' réceptions, dernière ' + String(suivi.brut).slice(0, 24) : 'Rien reçu'} ; ${suivi.envois} envois : ${suivi.ok} acceptés, ${suivi.tard} sans réponse, ${suivi.refus} refusés ; canaux ${p(tx)} et ${p(rx)}.`; };
      c.close = () => { c.on = false; device.removeEventListener('gattserverdisconnected', lost); if (owner.get(device) === c) { owner.delete(device); device.gatt.disconnect(); } lost(); }; // fermer avant de prévenir : l'appelant peut se reconnecter aussitôt
      return c;
    } catch (x) { const e = asErr(x, 'refus à l’étape ' + step); e.step = step; c.end?.(); if (!owner.get(device) || owner.get(device) === c) { owner.delete(device); device.gatt.disconnect(); } throw e; }
  }

  /* Appairage */
  async provision(device) {
    if (!Client.doux) return this.pair(device, 10000);
    for (let n = 1; ; n++) {
      if (n > 1) this.onTry?.(n); const avant = this.a;
      try { await this.pair(device, 3000); this.log('Allure ' + (Client.allure + 1) + ' : la lampe répond.'); return; }
      catch (e) { this.log(`Appairage, essai ${n}, allure ${Client.allure + 1} : ${e.message} (${e.step || 'échange'})`); if (this.a !== avant || n > 2 || n > 1 && e.step === 'service') throw e; suivante(); await sleep(1500 * this.pause); }
    }
  }
  async pair(device, delai) {
    const box = []; let wake; const push = (t, d) => { if (t === 3) { box.push(d); wake?.(); } };
    const g = await this.open(device, 0x1827, 0x2adb, 0x2adc, push);
    let dead = false; g.lost = () => { dead = true; wake?.(); };
    const get = async (type, name) => {
      const end = Date.now() + (name === 'capacités' ? delai : 10000); if (Client.doux) Client.etape({ capacités: 5, 'clé publique': 6, confirmation: 7, vérification: 7 }[name] || 8, name);
      while (!box.length) { if (dead) throw Error('lampe déconnectée pendant : ' + name); if (Date.now() > end) throw Error('pas de réponse : ' + name); await Promise.race([new Promise(r => wake = r), sleep(300)]); }
      const m = box.shift(); if (m[0] === 9) throw Error('la lampe refuse l’appairage (code ' + m[1] + ')');
      if (m[0] !== type) throw Error('réponse inattendue ' + m[0] + ' pendant : ' + name); return m.slice(1);
    };
    const put = (t, d) => g.write(3, cat([t], d));
    try {
      const inv = Uint8Array.of(0); let cap;
      for (let i = 1; !cap; i++) { try { await put(0, inv); cap = await get(1, 'capacités'); } catch (e) { if (!Client.doux) throw e; if (i > 2 || !g.on || g.recus || !/pas de réponse/.test(e.message)) { e.muet = !g.recus; e.message += '.' + g.bilan(); throw e; } await g.secoue(); } } if (!(cap[2] & 1)) throw Error('chiffrement non pris en charge');
      const start = new Uint8Array(5); await put(2, start);
      const me = await ecdh(); await put(3, me.pub);
      const peer = await get(3, 'clé publique'); if (eq(peer, me.pub)) throw Error('clé publique invalide');
      const secret = await me.secret(peer), inputs = cat(inv, cap, start, me.pub, peer), a = provKeys(secret, inputs), rP = rnd(16);
      await put(5, a.conf(rP)); const cD = await get(5, 'confirmation');
      await put(6, rP); const rD = await get(6, 'vérification');
      if (!eq(a.conf(rD), cD)) throw Error('vérification de la lampe échouée');
      const f = provKeys(secret, inputs, rP, rD), addr = this.s.next;
      // Clé enregistrée avant l'envoi : si la liaison tombe juste après, on pourra reprendre.
      this.s.nodes.push({ name: device.name || 'Lampe', addr, els: cap[0], dev: hex(f.dev), ctl: addr, ok: false, sure: false }); this.a = addr; this.s.next = addr + Math.max(1, cap[0]); this.save();
      await put(7, ccm(f.sk, f.nonce, cat(unhex(this.s.net), [0, 0, 0], be(this.s.iv, 4), be(addr, 2)), 8));
      await get(8, 'fin d’appairage');
      this.node.sure = true; this.save(); this.log('Appairage réussi.');
    } finally { g.lost = null; if (g.on) g.close(); }
  }

  /* Connexion au réseau */
  async connect(device, tries = 6) {
    let err; this.net.refresh(); const t0 = Date.now();
    // Au-delà de trois essais, on insiste au plus 40 s : après une coupure du Bluetooth, la lampe et le Mac mettent parfois du temps.
    for (let n = 1; n <= tries && (n <= 3 || Date.now() < Math.max(t0 + 40000, this.until || 0)); n++) {
      const t = Date.now(); if (n > 1) this.onTry?.(n);
      try {
        const g = this.nw ? await this.open(device, NW.svc, NW.ecrit, NW.dit, d => { if ((this.dits = (this.dits || 0) + 1) <= 4) this.log('Lampe → ' + hex(d)); }, true) : await this.open(device, 0x1828, 0x2add, 0x2ade, (t, d) => this.recv(t, d));
        this.gatt = g; this.bout = null; this.segs = new Map(); this.done = new Map(); this.last = new Map(); this.acks = new Map();
        g.lost = () => { if (this.gatt === g) this.gatt = null; for (const w of [...this.waits]) w.fail(Error('lampe déconnectée')); this.onState(); };
        if (this.nw) { this.sourd = false; if (tries > 1) this.log(`Liaison ouverte en ${((Date.now() - t) / 1000).toFixed(1)} s, essai ${n}.`); this.onState(); return; }
        if (Client.doux) Client.etape(5, 'premier échange'); await sleep(400 * this.pause); // laisse arriver la balise réseau
        this.sourd = false; if (Client.doux) for (let i = 1; !g.recus; i++) { try { await this.filter([0, 0]); } catch (e) { if (g.on && i > 2 && this.nodeOk(device)) { this.sourd = true; this.log('Aucune réponse ne remonte : ordres envoyés sans confirmation.' + g.bilan()); break; } if (!g.on || i > 2) throw Object.assign(Error('la lampe ne répond pas sur cette liaison.' + g.bilan()), { step: 'premier échange' }); if (!g.recus) await g.secoue(); } }
        if (!this.sourd) try { await this.filter([0, 0]); await this.filter(cat([1], be(this.me, 2), this.me !== 1 ? be(1, 2) : [])); } catch (e) { if (!g.on || !/pas de réponse/.test(e.message)) throw e; this.log('Filtre non confirmé : ' + e.message); }
        if (tries > 1) this.log(`Liaison ouverte en ${((Date.now() - t) / 1000).toFixed(1)} s, essai ${n}.`); this.onState(); return;
      } catch (e) { err = e; this.log(`Connexion, essai ${n} : ${e.message} (${e.step || 'réseau'}, ${((Date.now() - t) / 1000).toFixed(1)} s)`); this.drop(); if (Client.doux) { suivante(); if (e.step === 'service' && n > 1) throw e; } if (n < tries) await sleep((Client.doux ? 1200 : 2000) * this.pause); }
    }
    throw err;
  }
  // Lampe déjà configurée, et sans doute possible sur laquelle : la seule qu'on cherche, ou celle qu'on tenait.
  nodeOk(device) { const a = this.cherche ? this.cherche.length === 1 ? this.cherche[0] : null : this.a; return !!this.s.nodes.find(n => n.addr === a && (!n.did || !device.id || n.did === device.id))?.ok; }
  drop() { const g = this.gatt; this.gatt = null; if (g?.on) g.close(); this.onState(); }
  wait(match, ms, what) {
    let w; const p = new Promise((ok, fail) => { w = { match, ok, fail }; this.waits.add(w); });
    p.catch(() => {}); const r = limit(p, ms, 'pas de réponse : ' + what).finally(() => this.waits.delete(w)); r.catch(() => {}); return r;
  }
  emit(m) { for (const w of [...this.waits]) { const r = w.match(m); if (r) { this.waits.delete(w); w.ok(r); return; } } }
  async filter(p) {
    const w = this.wait(m => m.proxy && m.pdu[0] === 3 && m, Client.doux ? 2000 : 3000, 'filtre');
    await this.run(() => this.gatt.write(2, encNet(this.k, { ctl: 1, ttl: 0, seq: this.seq(), src: this.me, dst: 0, iv: this.s.iv, pdu: Uint8Array.from(p), proxy: true }))); return w;
  }
  run(f) { const p = this.q.then(() => { if (!this.online) throw Error('lampe déconnectée'); return f(); }); this.q = p.catch(() => {}); return p; }

  /* Émission d'un message, segmenté au besoin */
  send(dst, access, dev) {
    const n = this.node; if (n?.proto === 'nw') return this.run(() => this.gatt.write(0, access));
    if (dev || n?.proto || !n?.pre || access[0] !== 0x24) return this.emet(dst, access, dev);
    return n.pre === 1 ? this.emet(dst, enLong(access), dev) : this.emet(dst, access, dev).then(() => this.emet(dst, enLong(access), dev));
  }
  emet(dst, access, dev) {
    return this.run(async () => {
      const key = dev ? unhex(this.node.dev) : this.app, hdr = dev ? 0 : 64 | this.aid, iv = this.s.iv, seq = this.seq();
      const u = ccm(key, aNonce(dev, 0, seq, this.me, dst, iv), access, 4), net = (s, pdu) => this.gatt.write(0, encNet(this.k, { ttl: this.ttl ?? 5, seq: s, src: this.me, dst, iv, pdu }));
      if (u.length <= 15) return net(seq, cat([hdr], u));
      if (this.sourd) { const p = segment(hdr, seq, u); for (let t = 0; t < 2; t++) for (let i = 0; i < p.length; i++) await net(t || i ? this.seq() : seq, p[i]); return; }
      const parts = segment(hdr, seq, u), full = 2 ** parts.length - 1, id = dst + ':' + (seq & 0x1fff), a = { mask: 0 }; this.acks.set(id, a);
      try {
        for (let t = 0; t < 4; t++) {
          for (let i = 0; i < parts.length; i++) if (!(a.mask >> i & 1)) await net(t || i ? this.seq() : seq, parts[i]);
          for (let w = 0; w < 30 && a.mask !== full; w++) { if (!this.online) throw Error('lampe déconnectée'); await sleep(50); }
          if (a.mask === full) return;
        }
        throw Error('message non acquitté');
      } finally { this.acks.delete(id); }
    });
  }

  /* Réception */
  recv(type, d) {
    if (type === 1 && d[0] === 1 && d.length === 22 && eq(d.slice(2, 10), this.k.id) && eq(cmac(this.k.beacon, d.slice(1, 14)).slice(0, 8), d.slice(14))) {
      const iv = num(d.slice(10, 14)) - (d[1] >> 1 & 1); // pendant une mise à jour, on émet encore avec l'ancien indice
      if (iv > this.s.iv) { this.s.iv = iv; this.s.seq = this.s.top = 0; this.save(); this.log('Indice réseau mis à jour.'); }
      return;
    }
    if (type !== 0 && type !== 2) return; this.sourd = false;
    const m = decNet(this.k, d, this.s.iv, type === 2); if (!m) return;
    if (type === 2) { if (m.pdu[0] === 3) this.bout = m.src; return this.emit({ proxy: true, pdu: m.pdu }); } // la lampe reliée signe cette réponse de sa propre adresse, jamais une autre
    if (m.dst !== this.me && !(m.dst === 1 && this.tk)) return; // amaran et Aputure répondent à l'adresse 1, quel que soit l'émetteur
    if (m.ctl) { if (m.pdu[0] === 0) { const a = this.acks.get(m.src + ':' + (num(m.pdu.slice(1, 3)) >> 2 & 0x1fff)); if (a) a.mask |= num(m.pdu.slice(3, 7)); } return; }
    if (m.pdu[0] >> 7) {
      const h = segHead(m.pdu), id = m.src + ':' + h.zero;
      const ack = () => this.run(() => this.gatt.write(0, encNet(this.k, { ctl: 1, seq: this.seq(), src: this.me, dst: m.src, iv: this.s.iv, pdu: segAck(h.zero, 2 ** (h.n + 1) - 1) }))).catch(() => {});
      if (this.done.has(id)) return void ack();
      const b = this.segs.get(id) || {}; this.segs.set(id, b); b[h.o] = h.part;
      if (Object.keys(b).length <= h.n) return;
      this.segs.delete(id); this.done.set(id, 1); ack();
      let sq = (m.seq & ~0x1fff) | h.zero; if (sq > m.seq) sq -= 0x2000;
      return this.access(m, sq, h.hdr, h.szmic, cat(...Array.from({ length: h.n + 1 }, (_, i) => b[i])));
    }
    if (m.seq <= (this.last.get(m.src) ?? -1)) return; this.last.set(m.src, m.seq);
    this.access(m, m.seq, m.pdu[0], 0, m.pdu.slice(1));
  }
  access(m, seq, hdr, szmic, u) {
    const dev = !(hdr & 64), o = this.node; if (!o || m.src < o.addr || m.src >= o.addr + Math.max(1, o.els)) return;
    try { const brut = ccm(dev ? unhex(this.node.dev) : this.app, aNonce(dev, szmic, seq, m.src, m.dst, m.iv), u, szmic ? 8 : 4, true), p = dev || this.tk ? brut : enCourt(brut); if (!dev && this.tk) { const e = Tk.lit(p); this.dits = (this.dits || 0) + 1; if (this.dits <= 4) this.log('Lampe → ' + hex(p) + (e ? ' ' + JSON.stringify(e) : '')); if (e) this.etat = e; return this.emit({ src: m.src, dev, p }); }
      if (!dev && p[0] === 0x24 && p[1] === 0x39) { this.okAt = performance.now(); if (p[3]) this.log('Ordre refusé par la lampe : ' + hex(p)); return; } // accusé de réception d'un ordre
      if (!dev && !(p[1] === 0x32 && this.told)) { this.log('Lampe → ' + hex(p)); if (p[1] === 0x32) this.told = true; } this.emit({ src: m.src, dev, p }); } catch { this.log('Message illisible reçu de la lampe.'); }
  }
  async ask(dst, msg, dev, match, what, ms = 6000, tries = 3) {
    let err;
    for (let t = 0; t < tries; t++) { const w = this.wait(m => !m.proxy && m.src === dst && m.dev === !!dev && match(m.p), ms, what); try { await this.send(dst, msg, dev); return await w; } catch (e) { err = e; if (!this.online) break; } }
    throw err;
  }

  /* Configuration : modèles, clé d'application, liaison */
  async configure() {
    const n = this.node, op = (a, b) => p => p[0] === a && (b === undefined || p[1] === b) && p;
    const c = (await this.ask(n.addr, Uint8Array.of(0x80, 8, 0), true, op(2), 'composition')).slice(1);
    const le = i => c[i] | c[i + 1] << 8, h4 = v => v.toString(16).padStart(4, '0'), els = [];
    for (let i = 11; i + 4 <= c.length;) { const s = c[i + 2], v = c[i + 3]; i += 4; const e = { sig: [], ven: [] }; for (let j = 0; j < s; j++, i += 2) e.sig.push(h4(le(i))); for (let j = 0; j < v; j++, i += 4) e.ven.push(h4(le(i)) + ':' + h4(le(i + 2))); els.push(e); }
    this.log(`Fabricant ${h4(le(1))}, produit ${h4(le(3))}, version ${h4(le(5))}`); els.forEach((e, i) => this.log(`Élément ${i} : standard ${e.sig.join(' ') || '-'} ; constructeur ${e.ven.join(' ') || '-'}`));
    n.sure = true;
    let r = await this.ask(n.addr, cat([0, 0, 0, 0], this.app), true, op(0x80, 3), 'clé d’application'); if (r[2]) throw Error('clé d’application refusée (code ' + r[2] + ')');
    const tel = !els.some(e => e.ven.includes(VENDOR)) && (le(1) === 0x0211 || els.some(e => e.ven.some(v => v.startsWith(TELINK))) || Client.sidus(n.name)); n.cid = h4(le(1)); if (tel) { n.proto = 'tk'; n.pid = h4(le(3)); delete n.pre; delete n.autre; this.log('Lampe de la famille amaran et Aputure.'); } else delete n.proto;
    let at = els.findIndex(e => e.ven.includes(VENDOR)); const known = at >= 0; if (known || tel) delete n.autre; else n.autre = 1; if (!known) at = Math.max(0, tel ? els.findIndex(e => e.ven.some(v => v.startsWith(TELINK))) : -1, els.findIndex(e => e.ven.length));
    const list = known ? [VENDOR] : els[at]?.ven || []; if (!known && !tel) this.log('Modèle de commande habituel absent : essai avec ' + (list.join(' ') || 'aucun'));
    n.ctl = n.addr + at; let bound = 0; n.alts = [];
    // Le modèle de commande peut exister sur plusieurs éléments : on les ouvre tous, puis la lampe dit lequel répond.
    for (const [i, e] of els.entries()) for (const m of i === at ? list : tel ? [] : known ? e.ven.filter(v => v === VENDOR) : e.ven) {
      const a = n.addr + i, [cid, id] = m.split(':').map(x => parseInt(x, 16)); r = await this.ask(n.addr, cat([0x80, 0x3d, a & 255, a >> 8, 0, 0, cid & 255, cid >> 8, id & 255, id >> 8]), true, op(0x80, 0x3e), 'liaison');
      if (r[2]) this.log(`Liaison ${m} refusée (code ${r[2]})`); else { if (i === at) bound++; if (!n.alts.includes(a)) n.alts.push(a); } }
    if (!bound) throw Error('aucun modèle de commande utilisable');
    n.ok = true; this.save(); this.log('Lampe configurée.');
  }
  // Une SmallRig appairée peut rester sourde à nos ordres : autre écriture, ou commande sur un autre élément. On essaie tout une fois,
  // on garde ce qui répond. Si rien ne répond, les ordres partent sous les deux écritures : une lampe ignore celle qu'elle ne connaît pas.
  async dialecte() {
    const n = this.node; if (!n || n.proto || n.dit || this.sourd) return true;
    if (n.model && !n.pre) { n.dit = 1; this.save(); return true; } // elle a déjà dit son modèle avec l'écriture courte
    if (n.pre === 2 && n.cid) return false;
    if (!n.alts || !n.cid) await this.configure().catch(e => { if (!this.online) throw e; this.log('Nouvelle configuration : ' + e.message); });
    const repond = async () => {
      for (const q of [Cmd.version(), Cmd.status()]) try { const r = await this.ask(n.ctl, q, false, r => r[0] === 0x24 && r, 'langage', 1500, 1); this.carte = r.slice(1); return true; } catch (e) { if (!this.online) throw e; }
      const t = performance.now(); await this.cmd(Cmd.on()); for (let i = 0; i < 12 && !(this.okAt >= t); i++) await sleep(100); return this.okAt >= t; };
    const ctl = n.ctl; if (n.proto) return true; // la nouvelle configuration l'a reconnue
    // Constructeur inconnu : on lui parle d'abord comme à une amaran. Éteinte, elle se tait : on l'allume avant de conclure.
    if (n.autre) { n.proto = 'tk';
      for (let i = 0; i < 3; i++) { if (i === 1) await this.cmd(Tk.on()); try { await this.ask(n.ctl, Tk.status(), false, p => Tk.lit(p), 'langage', 1500, 1); delete n.pre; delete n.autre; this.save(); this.log('La lampe répond comme une amaran ou une Aputure.'); return true; } catch (e) { if (!this.online) { delete n.proto; throw e; } } }
      delete n.proto; }
    for (const a of [ctl, ...(n.alts || []).filter(a => a !== ctl)]) for (const p of [0, 1]) {
      n.ctl = a; n.pre = p; if (!await repond()) continue;
      n.dit = 1; if (!p) delete n.pre; this.save(); this.log(`La lampe comprend nos ordres : écriture ${p ? 'complète' : 'courte'}, élément ${a - n.addr}.`); return true; }
    n.ctl = ctl; n.pre = 2; this.save(); this.log('La lampe ne confirme aucun ordre. Ils partent sous les deux écritures.'); return false;
  }
  // Une Neewer n'a ni clé ni appairage : une fiche suffit pour la retrouver.
  neewer(device) { const addr = this.s.next; this.s.next = addr + 1; this.s.nodes.push({ name: device.name || 'Neewer', addr, els: 1, dev: '', ctl: addr, ok: true, sure: true, proto: 'nw' }); this.a = addr; this.save(); }
  cmd(p) { return this.send(this.node.ctl, p, false); }
  async read(p) { return (await this.ask(this.node.ctl, p, false, r => r[0] === 0x24 && r, 'lecture', 2500)).slice(1); }
  async forget() { if (this.nw) return this.forgetLocal(); await this.ask(this.node.addr, Uint8Array.of(0x80, 0x49), true, p => p[0] === 0x80 && p[1] === 0x4a && p, 'libération'); this.remove(); this.drop(); }
  async check(ms = 4000, tries = 2) { await this.ask(this.node.addr, Uint8Array.of(0x80, 8, 0), true, p => p[0] === 2 && p, 'identité', ms, tries); }
  // Ouvre la liaison et cherche laquelle de nos lampes est au bout. D'abord sans relais (TTL 0) : seule la lampe reliée peut répondre.
  async find(device, addrs, tries) {
    this.reached = false; this.cherche = addrs; try { await this.connect(device, tries); } finally { this.cherche = null; } if (this.sourd) { this.a = addrs[0]; this.ttl = 5; return this.a; }
    const de = a => this.s.nodes.find(n => n.addr === a), vraie = addrs.find(a => { const n = de(a); return n && this.bout >= a && this.bout < a + Math.max(1, n.els); }); this.orpheline = false;
    if (vraie !== undefined) { this.a = vraie; return vraie; }
    // Adresse inconnue : une lampe de notre réseau dont la fiche a disparu. Les autres peuvent répondre à travers elle : on ne croit que le direct.
    const relais = a => { const n = de(a); return this.bout == null && (!n?.did || !device.id || n.did === device.id); };
    try { for (const t of [0, 5]) for (const a of addrs) { if (t && !relais(a)) continue; this.a = a; this.ttl = t; try { await this.check(2500, 1); return a; } catch (e) { if (!this.online) throw e; } } } finally { this.ttl = 5; }
    this.a = null; this.orpheline = this.bout != null && !this.s.nodes.some(n => this.bout >= n.addr && this.bout < n.addr + Math.max(1, n.els)); return null;
  }
  // Signe de vie : la version (la RC 100C y répond), sinon le TTL, sinon la composition. On garde la question qui marche.
  async ping() {
    if (this.nw) return this.cmd(nw(0x84)); // l'envoi lui-même échoue si la liaison est morte
    const n = this.node.addr, ways = {
      version: () => this.ask(this.node.ctl, Cmd.version(), false, r => r[0] === 0x24 && r, 'présence', 2500, 1),
      ttl: () => this.ask(n, Uint8Array.of(0x80, 0x0c), true, p => p[0] === 0x80 && p[1] === 0x0e && p, 'présence', 2500, 1),
      composition: () => this.check(4000, 1) }; if (this.tk) delete ways.version; // une amaran éteinte ne répond plus aux questions sur la lumière, mais le réseau répond toujours
    let err; for (const m of this.how ? [this.how] : Object.keys(ways)) try { await ways[m](); this.how = m; return; } catch (e) { err = e; if (!this.online) break; }
    throw err;
  }
  async model() { if (this.node?.proto) return null; const lu = this.carte; this.carte = null; const lire = t => String.fromCharCode(...t), t = lu && /_V/.test(lire(lu)) ? lu : await this.read(Cmd.version()), m = lire(t).match(/([A-Za-z0-9][A-Za-z0-9 +.-]*)\w*?_V([\w.]+)\W*$/); return m && { name: m[1].trim(), ver: m[2] }; }
  forgetLocal() { this.remove(); this.drop(); }
}
return { cat, hex, unhex, be, num, eq, aes, cmac, ccm, s1, k1, k2, k3, k4, netKeys, encNet, decNet, aNonce, segment, segHead, segAck, provKeys, ecdh, frags, joiner, lq, Cmd, Tk, Nw, NW, Net, Client, halt, sleep, rnd, long, asErr };
})();
