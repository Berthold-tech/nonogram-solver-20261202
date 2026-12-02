// Nonogram solver: exact DP line solver + full probing + DFS (probe at every
// node). Practice 600,000 (solves i001-i006; the 60-70px puzzles need far more
// search than the wall allows). Budgets count line solves, never the clock.
// RESUBMIT FIX (v2): the first entry timed out on the server (local 31s per
// execution, server sandbox ~2x slower, 60s wall). Per-puzzle budgets are cut
// (small 100k / medium 150k / large 80k line solves) and a GLOBAL work cap of
// 400k line solves bounds the whole set to ~10s local, ~20s on the server.
// A puzzle that exhausts its budget still writes its best-so-far grid, so a
// run always completes and never times out.
import {mkdirSync, readdirSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const _pe = new Int16Array(71), _pf = new Int16Array(71);
const _fw = new Uint8Array(36 * 71), _bw = new Uint8Array(36 * 72), _fl = new Int32Array(71);
let W = 0, B = 0, G = 0;
const GB = 400000;
function sl(L, C, o) {
  const n = L.length, k = C.length;
  for (let i = 0; i < n; i++) { _pe[i + 1] = _pe[i] + (L[i] === 2 ? 1 : 0); _pf[i + 1] = _pf[i] + (L[i] === 1 ? 1 : 0); }
  const w = n + 1;
  for (let i = 0; i <= n; i++) _fw[i] = _pf[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const l = C[j - 1], b = j * w, q = (j - 1) * w;
    _fw[b] = 0;
    for (let i = 1; i <= n; i++) {
      let ok = _fw[b + i - 1] === 1 && L[i - 1] !== 1;
      const s = i - l;
      if (!ok && s >= 0 && _pe[i] - _pe[s] === 0) ok = j === 1 ? _fw[s] === 1 : s >= 1 && L[s - 1] !== 1 && _fw[q + s - 1] === 1;
      _fw[b + i] = ok ? 1 : 0;
    }
  }
  if (_fw[k * w + n] !== 1) return false;
  const w2 = n + 2;
  for (let i = 0; i <= n; i++) _bw[k * w2 + i] = _pf[n] - _pf[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const l = C[j], b = j * w2, q = (j + 1) * w2;
    _bw[b + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let ok = L[i] !== 1 && _bw[b + i + 1] === 1;
      const e = i + l;
      if (!ok && e <= n && _pe[e] - _pe[i] === 0) ok = j === k - 1 ? _bw[k * w2 + e] === 1 : e < n && L[e] !== 1 && _bw[q + e + 1] === 1;
      _bw[b + i] = ok ? 1 : 0;
    }
  }
  _fl.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const l = C[j], f = j * w;
    for (let s = 0; s + l <= n; s++) {
      if (_pe[s + l] - _pe[s] !== 0) continue;
      if (!(j === 0 ? _fw[s] === 1 : s >= 1 && L[s - 1] !== 1 && _fw[f + s - 1] === 1)) continue;
      const e = s + l;
      if (!(j === k - 1 ? _bw[k * w2 + e] === 1 : e < n && L[e] !== 1 && _bw[(j + 1) * w2 + e + 1] === 1)) continue;
      _fl[s]++; _fl[e]--;
    }
  }
  let r = 0;
  for (let c = 0; c < n; c++) {
    r += _fl[c];
    let ce = false;
    if (L[c] !== 1) for (let j = 0; j <= k; j++) if (_fw[j * w + c] === 1 && _bw[j * w2 + c + 1] === 1) { ce = true; break; }
    const cf = r > 0;
    if (!cf && !ce) return false;
    o[c] = cf && ce ? 0 : cf ? 1 : 2;
  }
  return true;
}

// propagate p's grid g to a fixed point. dr0/dc0 optionally seed the dirty
// sets (a trial passes only the changed cell's row/col). Returns
// 'solved'|'stuck'|'contradiction'; counts line solves in W (per puzzle)
// and G (whole set).
function pg(p, g, dr0, dc0) {
  const rb = new Int8Array(p.W), ro = new Int8Array(p.W);
  const cb = new Int8Array(p.H), co = new Int8Array(p.H);
  const dr = dr0 || new Uint8Array(p.H).fill(1);
  const dc = dc0 || new Uint8Array(p.W).fill(1);
  for (let m = true; m;) {
    m = false;
    for (let y = 0; y < p.H; y++) {
      if (!dr[y]) continue; dr[y] = 0;
      for (let x = 0; x < p.W; x++) rb[x] = g[y * p.W + x];
      if (!sl(rb, p.rows[y], ro)) return 'contradiction';
      W++; G++;
      for (let x = 0; x < p.W; x++) if (ro[x] !== rb[x]) { g[y * p.W + x] = ro[x]; dc[x] = 1; m = true; }
    }
    for (let x = 0; x < p.W; x++) {
      if (!dc[x]) continue; dc[x] = 0;
      for (let y = 0; y < p.H; y++) cb[y] = g[y * p.W + x];
      if (!sl(cb, p.cols[x], co)) return 'contradiction';
      W++; G++;
      for (let y = 0; y < p.H; y++) if (co[y] !== cb[y]) { g[y * p.W + x] = co[y]; dr[y] = 1; m = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === 0) return 'stuck';
  return 'solved';
}
function tr(p, g, c, v) {
  const h = g.slice(); h[c] = v;
  const dr = new Uint8Array(p.H), dc = new Uint8Array(p.W);
  dr[(c / p.W) | 0] = 1; dc[c % p.W] = 1;
  return {g: h, s: pg(p, h, dr, dc)};
}
function pb(p, g) {
  let r = pg(p, g);
  if (r !== 'stuck') return r;
  for (let mv = true; mv;) {
    mv = false;
    for (let c = 0; c < g.length; c++) {
      if (g[c] !== 0) continue;
      const a = tr(p, g, c, 1);
      if (a.s === 'solved') { g.set(a.g); return 'solved'; }
      const b = tr(p, g, c, 2);
      if (W > B || G > GB) return 'stuck';
      if (a.s === 'contradiction' && b.s === 'contradiction') return 'contradiction';
      if (a.s === 'contradiction') { g.set(b.g); mv = true; continue; }
      if (b.s === 'contradiction') { g.set(a.g); mv = true; continue; }
      let ch = false;
      for (let i = 0; i < g.length; i++) if (g[i] === 0 && a.g[i] !== 0 && a.g[i] === b.g[i]) { g[i] = a.g[i]; ch = true; }
      if (ch) { r = pg(p, g); if (r !== 'stuck') return r; mv = true; }
    }
  }
  return 'stuck';
}
function bc(p, g) {
  let best = -1, bn = 1e9;
  for (let y = 0; y < p.H; y++) {
    let n = 0, f = -1;
    for (let x = 0; x < p.W; x++) if (g[y * p.W + x] === 0) { n++; if (f < 0) f = y * p.W + x; }
    if (n > 0 && n < bn) { bn = n; best = f; }
  }
  for (let x = 0; x < p.W; x++) {
    let n = 0, f = -1;
    for (let y = 0; y < p.H; y++) if (g[y * p.W + x] === 0) { n++; if (f < 0) f = y * p.W + x; }
    if (n > 0 && n < bn) { bn = n; best = f; }
  }
  return best;
}
function sr(p, g) {
  let cur = g;
  const st = [];
  for (;;) {
    const s = pb(p, cur);
    if (s === 'solved') return cur;
    if (s === 'contradiction' || W > B || G > GB) {
      if (W > B || G > GB) return null;
      let ad = false;
      while (st.length > 0) {
        const f = st[st.length - 1];
        if (f.n < 2) { cur = f.g.slice(); cur[f.c] = f.n++ === 0 ? 1 : 2; ad = true; break; }
        st.pop();
      }
      if (!ad) return null;
      continue;
    }
    const c = bc(p, cur);
    st.push({g: cur.slice(), c, n: 1});
    cur = cur.slice(); cur[c] = 1;
  }
}
for (const id of readdirSync(I).sort()) {
  const L = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const [Ww, H] = L[0].split(' ').map(Number);
  const cl = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const p = {W: Ww, H, rows: L.slice(1, 1 + H).map(cl), cols: L.slice(1 + H, 1 + H + Ww).map(cl)};
  const A = Ww * H;
  W = 0; B = A <= 900 ? 100000 : A <= 2500 ? 150000 : 80000;
  const g = new Int8Array(Ww * H);
  const r = pg(p, g);
  const s = r === 'solved' || r === 'contradiction' ? g : sr(p, g) ?? g;
  const o = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < Ww; x++) row += s[y * Ww + x] === 1 ? '#' : '.';
    o.push(row);
  }
  mkdirSync(join(O, id), {recursive: true});
  writeFileSync(join(O, id, 'solution.txt'), o.join('\n') + '\n');
}
