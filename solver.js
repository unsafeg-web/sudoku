/* 数独エンジン：問題生成・手筋による解答・難易度判定・ヒント */
(function (G) {
'use strict';
const R = i => i / 9 | 0, C = i => i % 9, B = i => (R(i) / 3 | 0) * 3 + (C(i) / 3 | 0);
const UNITS = [];
for (let r = 0; r < 9; r++) UNITS.push([...Array(9)].map((_, c) => r * 9 + c));
for (let c = 0; c < 9; c++) UNITS.push([...Array(9)].map((_, r) => r * 9 + c));
for (let b = 0; b < 9; b++) { const r0 = (b / 3 | 0) * 3, c0 = b % 3 * 3, u = []; for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) u.push((r0 + r) * 9 + c0 + c); UNITS.push(u); }
const CU = [...Array(81)].map((_, i) => [R(i), 9 + C(i), 18 + B(i)]);
const SEE = new Uint8Array(6561);
const PEERS = [...Array(81)].map((_, i) => { const a = []; for (let j = 0; j < 81; j++) if (j !== i && (R(j) === R(i) || C(j) === C(i) || B(j) === B(i))) { a.push(j); SEE[i * 81 + j] = 1; } return a; });
const pc = m => { let n = 0; while (m) { m &= m - 1; n++; } return n; };
const dig = m => { const a = []; for (let d = 1; d <= 9; d++) if (m >> (d - 1) & 1) a.push(d); return a; };
const bit = d => 1 << (d - 1);
function rng(seed) { let a = seed >>> 0; return () => { a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
function hash(s) { let h = 2166136261; for (const ch of s) { h ^= ch.charCodeAt(0); h = Math.imul(h, 16777619); } return h >>> 0; }
const shuf = (a, rnd) => { for (let i = a.length - 1; i > 0; i--) { const j = rnd() * (i + 1) | 0; [a[i], a[j]] = [a[j], a[i]]; } return a; };
function combos(a, n, s = 0, pre = [], out = []) { if (pre.length === n) { out.push(pre.slice()); return out; } for (let i = s; i <= a.length - (n - pre.length); i++) { pre.push(a[i]); combos(a, n, i + 1, pre, out); pre.pop(); } return out; }

/* 総当たり（完成盤面の生成用） */
function search(g, limit, rnd) {
  const Rm = Array(9).fill(0), Cm = Array(9).fill(0), Xm = Array(9).fill(0);
  for (let i = 0; i < 81; i++) if (g[i]) { const m = bit(g[i]); Rm[R(i)] |= m; Cm[C(i)] |= m; Xm[B(i)] |= m; }
  let count = 0;
  const rec = () => {
    let best = -1, bm = 0, bc = 10;
    for (let i = 0; i < 81; i++) if (!g[i]) { const m = ~(Rm[R(i)] | Cm[C(i)] | Xm[B(i)]) & 511, n = pc(m); if (n < bc) { bc = n; best = i; bm = m; if (n < 2) break; } }
    if (best < 0) { count++; return count >= limit; }
    if (!bc) return false;
    const ds = dig(bm); if (rnd) shuf(ds, rnd);
    const r = R(best), c = C(best), x = B(best);
    for (const d of ds) { const m = bit(d); g[best] = d; Rm[r] |= m; Cm[c] |= m; Xm[x] |= m; if (rec()) return true; Rm[r] &= ~m; Cm[c] &= ~m; Xm[x] &= ~m; }
    g[best] = 0; return false;
  };
  rec(); return count;
}

function cands(g) { const c = Array(81).fill(0); for (let i = 0; i < 81; i++) if (!g[i]) { let m = 511; for (const p of PEERS[i]) if (g[p]) m &= ~bit(g[p]); c[i] = m; } return c; }
function placedMask(g, u) { let m = 0; for (const i of UNITS[u]) if (g[i]) m |= bit(g[i]); return m; }

/* ---- 手筋 ---- */
function tFull(g) { for (let u = 0; u < 27; u++) { let e = -1, n = 0; for (const i of UNITS[u]) if (!g[i]) { n++; e = i; } if (n === 1) { const d = dig(511 & ~placedMask(g, u))[0]; return { p: [e, d], u, d, cells: UNITS[u] }; } } return null; }
function hs(g, c, u0, u1) {
  for (let u = u0; u < u1; u++) { const pm = placedMask(g, u); for (let d = 1; d <= 9; d++) { if (pm & bit(d)) continue; let cell = -1, n = 0; for (const i of UNITS[u]) if (!g[i] && c[i] & bit(d)) { n++; cell = i; if (n > 1) break; } if (n === 1) return { p: [cell, d], u, d, cells: UNITS[u] }; } }
  return null;
}
const tHsb = (g, c) => hs(g, c, 18, 27), tHsl = (g, c) => hs(g, c, 0, 18);
function tNs(g, c) { for (let i = 0; i < 81; i++) if (!g[i] && pc(c[i]) === 1) return { p: [i, dig(c[i])[0]], cells: PEERS[i].filter(j => g[j]) }; return null; }
function tPoint(g, c) {
  for (let b = 18; b < 27; b++) for (let d = 1; d <= 9; d++) {
    const m = bit(d), cs = UNITS[b].filter(i => !g[i] && c[i] & m); if (cs.length < 2) continue;
    for (const k of [0, 1]) { const l = CU[cs[0]][k]; if (cs.every(i => CU[i][k] === l)) { const e = UNITS[l].filter(i => CU[i][2] !== b && !g[i] && c[i] & m).map(i => [i, m]); if (e.length) return { e, u: b, u2: l, d, cells: cs }; } }
  }
  return null;
}
function tClaim(g, c) {
  for (let u = 0; u < 18; u++) for (let d = 1; d <= 9; d++) {
    const m = bit(d), cs = UNITS[u].filter(i => !g[i] && c[i] & m); if (cs.length < 2) continue;
    const b = CU[cs[0]][2], k = u < 9 ? 0 : 1;
    if (cs.every(i => CU[i][2] === b)) { const e = UNITS[b].filter(i => CU[i][k] !== u && !g[i] && c[i] & m).map(i => [i, m]); if (e.length) return { e, u, u2: b, d, cells: cs }; }
  }
  return null;
}
function nSub(n) {
  return (g, c) => {
    for (let u = 0; u < 27; u++) {
      const em = UNITS[u].filter(i => !g[i]); if (em.length <= n) continue;
      const cs = em.filter(i => pc(c[i]) <= n); if (cs.length < n) continue;
      for (const cb of combos(cs, n)) { let m = 0; for (const i of cb) m |= c[i]; if (pc(m) !== n) continue; const e = em.filter(i => !cb.includes(i) && c[i] & m).map(i => [i, c[i] & m]); if (e.length) return { e, u, cells: cb, ds: m }; }
    }
    return null;
  };
}
function hSub(n) {
  return (g, c) => {
    for (let u = 0; u < 27; u++) {
      const em = UNITS[u].filter(i => !g[i]); if (em.length <= n) continue;
      const pm = placedMask(g, u), pos = {}, ds = [];
      for (let d = 1; d <= 9; d++) { if (pm & bit(d)) continue; const p = em.filter(i => c[i] & bit(d)); if (p.length >= 2 && p.length <= n) { pos[d] = p; ds.push(d); } }
      if (ds.length < n) continue;
      for (const cb of combos(ds, n)) {
        const set = new Set(); cb.forEach(d => pos[d].forEach(i => set.add(i))); if (set.size !== n) continue;
        let m = 0; cb.forEach(d => m |= bit(d)); const cells = [...set];
        const e = cells.filter(i => c[i] & ~m).map(i => [i, c[i] & ~m]); if (e.length) return { e, u, cells, ds: m };
      }
    }
    return null;
  };
}
function fish(n) {
  return (g, c) => {
    for (let d = 1; d <= 9; d++) {
      const m = bit(d);
      for (const o of [0, 1]) {
        const base = [], cr = {};
        for (let k = 0; k < 9; k++) { const u = o ? 9 + k : k; const cs = UNITS[u].filter(i => !g[i] && c[i] & m); if (cs.length >= 2 && cs.length <= n) { base.push(u); cr[u] = cs.map(i => o ? R(i) : C(i)); } }
        if (base.length < n) continue;
        for (const cb of combos(base, n)) {
          const xs = new Set(); cb.forEach(u => cr[u].forEach(x => xs.add(x))); if (xs.size !== n) continue;
          const cross = [...xs].map(x => o ? x : 9 + x), e = [];
          for (const cu of cross) for (const i of UNITS[cu]) if (!g[i] && c[i] & m && !cb.includes(CU[i][o])) e.push([i, m]);
          if (e.length) return { e, d, base: cb, cross, cells: cb.flatMap(u => UNITS[u].filter(i => !g[i] && c[i] & m)) };
        }
      }
    }
    return null;
  };
}
function tYw(g, c) {
  for (let p = 0; p < 81; p++) {
    if (g[p] || pc(c[p]) !== 2) continue;
    const P = PEERS[p].filter(i => !g[i] && pc(c[i]) === 2);
    for (const q1 of P) {
      const a = c[q1] & c[p]; if (pc(a) !== 1) continue; const z = c[q1] & ~c[p]; if (pc(z) !== 1) continue; const want = (c[p] & ~a) | z;
      for (const q2 of P) {
        if (q2 === q1 || c[q2] !== want) continue;
        const e = []; for (let i = 0; i < 81; i++) if (i !== q1 && i !== q2 && !g[i] && c[i] & z && SEE[q1 * 81 + i] && SEE[q2 * 81 + i]) e.push([i, z]);
        if (e.length) return { e, cells: [p, q1, q2], d: dig(z)[0] };
      }
    }
  }
  return null;
}
function tXyz(g, c) {
  for (let p = 0; p < 81; p++) {
    if (g[p] || pc(c[p]) !== 3) continue;
    const P = PEERS[p].filter(i => !g[i] && pc(c[i]) === 2 && (c[i] & ~c[p]) === 0);
    for (let x = 0; x < P.length; x++) for (let y = x + 1; y < P.length; y++) {
      const q1 = P[x], q2 = P[y]; if ((c[q1] | c[q2]) !== c[p]) continue; const z = c[q1] & c[q2]; if (pc(z) !== 1) continue;
      const e = []; for (let i = 0; i < 81; i++) if (i !== p && i !== q1 && i !== q2 && !g[i] && c[i] & z && SEE[p * 81 + i] && SEE[q1 * 81 + i] && SEE[q2 * 81 + i]) e.push([i, z]);
      if (e.length) return { e, cells: [p, q1, q2], d: dig(z)[0] };
    }
  }
  return null;
}

/* lv: その手筋が初めて必要になる難易度（1=入門 … 6=名人） */
const TECH = [
  { k: 'full', lv: 1, w: 1, f: tFull },
  { k: 'hsb', lv: 1, w: 1, f: tHsb },
  { k: 'hsl', lv: 2, w: 2, f: tHsl },
  { k: 'ns', lv: 2, w: 3, f: tNs },
  { k: 'point', lv: 3, w: 8, f: tPoint },
  { k: 'claim', lv: 3, w: 8, f: tClaim },
  { k: 'np', lv: 4, w: 15, f: nSub(2) },
  { k: 'hp', lv: 4, w: 18, f: hSub(2) },
  { k: 'nt', lv: 4, w: 20, f: nSub(3) },
  { k: 'xw', lv: 5, w: 30, f: fish(2) },
  { k: 'ht', lv: 5, w: 30, f: hSub(3) },
  { k: 'yw', lv: 5, w: 35, f: tYw },
  { k: 'sf', lv: 6, w: 45, f: fish(3) },
  { k: 'xyz', lv: 6, w: 45, f: tXyz },
  { k: 'nq', lv: 6, w: 50, f: nSub(4) },
];
const TL = Object.fromEntries(TECH.map(t => [t.k, t.lv]));

function apply(g, c, s) {
  if (s.p) { const [i, d] = s.p, m = bit(d); g[i] = d; c[i] = 0; for (const p of PEERS[i]) c[p] &= ~m; }
  else for (const [i, m] of s.e) c[i] &= ~m;
}
function step(g, c, maxLv = 6) { for (const T of TECH) { if (T.lv > maxLv) break; const s = T.f(g, c); if (s) { s.k = T.k; return s; } } return null; }

/* 手筋だけで解けるかを判定。解ければ答えは1つに決まる */
function grade(puz, maxLv = 6) {
  const g = puz.slice(), c = cands(g), used = {}; let level = 0, score = 0;
  for (;;) {
    let empty = 0; for (let i = 0; i < 81; i++) if (!g[i]) { empty++; if (!c[i]) return { ok: false, level, score, used }; }
    if (!empty) return { ok: true, level, score, used };
    const s = step(g, c, maxLv); if (!s) return { ok: false, level, score, used };
    apply(g, c, s); used[s.k] = (used[s.k] || 0) + 1; level = Math.max(level, TL[s.k]); score += TECH.find(t => t.k === s.k).w;
  }
}

/* 現在の盤面から次に決まるマスを探す（ヒント用） */
function hint(cur) {
  const g = cur.slice(), c = cands(g), pre = [];
  for (let n = 0; n < 400; n++) {
    const s = step(g, c); if (!s) return { pre, step: null };
    if (s.p) return { pre, step: s };
    pre.push(s); apply(g, c, s);
  }
  return { pre, step: null };
}

const FLOOR = [0, 38, 30, 26, 17, 17, 17];
function genOnce(lv, rnd) {
  const sol = Array(81).fill(0); search(sol, 1, rnd);
  const p = sol.slice(); let left = 81; const fl = FLOOR[lv];
  const ok = () => grade(p, lv).ok;
  for (const i of shuf([...Array(41).keys()], rnd)) {
    if (left <= fl) break;
    const j = 80 - i, pr = i === j ? [i] : [i, j]; if (left - pr.length < fl) continue;
    const kv = pr.map(k => p[k]); pr.forEach(k => p[k] = 0);
    if (ok()) left -= pr.length; else pr.forEach((k, n) => p[k] = kv[n]);
  }
  if (lv >= 3) for (const i of shuf([...Array(81).keys()], rnd)) { if (!p[i]) continue; const k = p[i]; p[i] = 0; if (ok()) left--; else p[i] = k; }
  const r = grade(p, lv);
  return { puz: p, sol, level: r.level, score: r.score, used: r.used, clues: left };
}
/* 指定の難易度ちょうどの問題を作る。見つからなければ一番近いものを返す */
function make(lv, rnd = Math.random, timeMs = 5000, maxTries = 1e9) {
  const t0 = Date.now(); let best = null, n = 0;
  for (;;) {
    const r = genOnce(lv, rnd); n++;
    if (r.level === lv) return Object.assign(r, { tries: n, exact: true });
    if (!best || r.level > best.level || (r.level === best.level && r.score > best.score)) best = r;
    if (n >= maxTries || Date.now() - t0 > timeMs) return Object.assign(best, { tries: n, exact: false });
  }
}

G.Sudoku = { UNITS, PEERS, CU, TECH, cands, grade, hint, make, rng, hash, pc, dig, bit };
})(typeof self !== 'undefined' ? self : globalThis);
