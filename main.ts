// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261129 — revision 3.
//
// Two passes, both deterministic (node budgets only, never the clock):
//   Pass A: rev2's six-view two-phase search (twophase.mjs solve()) at a modest budget —
//           a verified incumbent at least as good as rev2's on every cube.
//   Pass B: optimal-seeking IDA* over total depth D (ascending from a lower bound), per view,
//           with capped (D, d1) slices revisited in rounds. Phase-1 pruning uses an exact
//           distance-to-G1 ball (BFS to depth 6 in twist/flip/slice space) on top of rev2's
//           pruning tables; phase-2 uses two extra exact tables (cornerPerm x slicePerm and
//           udEdgePerm x slicePerm) for a tight d2min. First solution found at depth D is
//           kept; smaller unfinished depths are retried with leftover budget.
//
// Every candidate is verified by replay before it replaces the incumbent. If pass B finds
// nothing better, the pass-A incumbent stands.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Cube, BASIC, moveName } from './cube.mjs';
import { initTables, solve, _T as T, _COORD as COORD } from './twophase.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FACES = 'URFDLB';

// ---------------------------------------------------------------- budgets (nodes, deterministic)
const PASS_A_NODES_PER_VIEW = 450000;
const PASS_B_POOL = 39000000; // total pass-B nodes across all cubes
const SLICE_NODES = 25000; // per (cube, view, D) slice caps by round

// ---------------------------------------------------------------- tables (rev2's, via initTables)
initTables();
const N_SLICE1 = 495, N_SLICE2 = 24;
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let face = 0; face < 6; face++) if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return Int8Array.from(out);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) => Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));
const sliceMove = new Int32Array(495 * 18);
for (let s = 0; s < 495; s++) for (let m = 0; m < 18; m++) sliceMove[s * 18 + m] = (T.FRtoBR[s * 24 * 18 + m] / 24) | 0;

const cornerParity = (cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};
const dist1 = (flip, twist, slice) => Math.max(T.sliceFlip[N_SLICE1 * flip + slice], T.sliceTwist[N_SLICE1 * twist + slice], T.tfp[twist * 2048 + flip]);
const dist2base = (urtodf, urftodlf, frtobr, parity, urtoul, ubtodf) =>
  Math.max(T.sliceURtoDFParity[(N_SLICE2 * urtodf + frtobr) * 2 + parity], T.sliceURFtoDLFParity[(N_SLICE2 * urftodlf + frtobr) * 2 + parity],
    T.sliceURtoULParity[(N_SLICE2 * urtoul + frtobr) * 2 + parity], T.sliceUBtoDFParity[(N_SLICE2 * ubtodf + frtobr) * 2 + parity]);

// ---- corner-perm coordinate + phase-2 tables + G1 ball ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const enc8 = (a) => { let idx = 0; for (let i = 0; i < 8; i++) { let c = 0; for (let j = i + 1; j < 8; j++) if (a[j] < a[i]) c++; idx += c * FACT[7 - i]; } return idx; };
function dec8(idx, a) { const avail = [0, 1, 2, 3, 4, 5, 6, 7]; for (let i = 0; i < 8; i++) { const f = FACT[7 - i]; const k = (idx / f) | 0; idx -= k * f; a[i] = avail[k]; avail.splice(k, 1); } }

const cpMove = new Int32Array(40320 * 18);
{
  const cp = new Array(8), cur = new Array(8), nc = new Array(8);
  for (let s = 0; s < 40320; s++) {
    dec8(s, cp);
    for (let f = 0; f < 6; f++) {
      for (let i = 0; i < 8; i++) cur[i] = cp[i];
      for (let k = 0; k < 3; k++) { for (let to = 0; to < 8; to++) nc[to] = cur[BASIC[f].cp[to]]; for (let to = 0; to < 8; to++) cur[to] = nc[to]; cpMove[s * 18 + f * 3 + k] = enc8(cur); }
    }
  }
}
const cpermDist = new Uint8Array(40320).fill(255);
{
  const q = new Int32Array(40320); let h = 0, t = 0;
  cpermDist[0] = 0; q[t++] = 0;
  while (h < t) { const s = q[h++], d = cpermDist[s] + 1, b = s * 18; for (let m = 0; m < 18; m++) { const n = cpMove[b + m]; if (cpermDist[n] === 255) { cpermDist[n] = d; q[t++] = n; } } }
}
function bfs2(move8) {
  const tab = new Uint8Array(40320 * 24).fill(255);
  const q = new Int32Array(40320 * 24); let h = 0, t = 0;
  tab[0] = 0; q[t++] = 0;
  while (h < t) {
    const s = q[h++], d = tab[s] + 1;
    const a = (s / 24) | 0, fr = s - a * 24, ab = a * 18, fb = fr * 18;
    for (let k = 0; k < 10; k++) { const m = MOVES2[k]; const n = move8[ab + m] * 24 + T.FRtoBR[fb + m]; if (tab[n] === 255) { tab[n] = d; q[t++] = n; } }
  }
  return tab;
}
const cornerSlice2 = bfs2(cpMove);
const udMove = new Int32Array(40320 * 18);
{
  const ep = new Array(12), cur = new Array(12), ne = new Array(12);
  for (let s = 0; s < 40320; s++) {
    dec8(s, ep); ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11;
    for (let f = 0; f < 6; f++) {
      for (let i = 0; i < 12; i++) cur[i] = ep[i];
      for (let k = 0; k < 3; k++) { for (let to = 0; to < 12; to++) ne[to] = cur[BASIC[f].ep[to]]; for (let to = 0; to < 12; to++) cur[to] = ne[to]; udMove[s * 18 + f * 3 + k] = enc8(cur); }
    }
  }
}
const udSlice2 = bfs2(udMove);

const BALL_DEPTH = 7;
// Exact dist-to-G1 within 7: ball6 in grouped (twist,flip) slices + hash set of depth-7
// frontier keys. Build: radix sort-merge BFS over Uint32 keys ((twist*2048+flip)*495+slice).
const tfIndex = new Int32Array(2187 * 2048).fill(-1);
let ballSlices = new Uint16Array(0), ballGroupDists = new Uint8Array(0);
const F7_BITS = 24, F7_SIZE = 1 << F7_BITS, F7_MASK = F7_SIZE - 1;
const f7Keys = new Int32Array(F7_SIZE);
{
  const radixSort = (a, scratch) => {
    const cnt = new Int32Array(65536);
    for (let i = 0; i < a.length; i++) cnt[a[i] & 65535]++;
    let sum = 0;
    for (let i = 0; i < 65536; i++) { const c = cnt[i]; cnt[i] = sum; sum += c; }
    for (let i = 0; i < a.length; i++) { const v = a[i]; scratch[cnt[v & 65535]++] = v; }
    cnt.fill(0);
    for (let i = 0; i < a.length; i++) cnt[scratch[i] >>> 16]++;
    sum = 0;
    for (let i = 0; i < 65536; i++) { const c = cnt[i]; cnt[i] = sum; sum += c; }
    for (let i = 0; i < a.length; i++) { const v = scratch[i]; a[cnt[v >>> 16]++] = v; }
  };
  let accK = new Uint32Array([0]);
  let accD = new Uint8Array([0]);
  let frontier = new Uint32Array([0]);
  let scratch = new Uint32Array(0);
  const expand = (frontier) => {
    const cand = new Uint32Array(frontier.length * 18);
    let ci = 0;
    for (let i = 0; i < frontier.length; i++) {
      const key = frontier[i];
      const slice = key % 495, tf = (key / 495) | 0, flip = tf % 2048, twist = (tf / 2048) | 0;
      const tb = twist * 18, fb = flip * 18, sb = slice * 18;
      for (let m = 0; m < 18; m++) cand[ci++] = (T.twist[tb + m] * 2048 + T.flip[fb + m]) * 495 + sliceMove[sb + m];
    }
    if (scratch.length < cand.length) scratch = new Uint32Array(cand.length);
    radixSort(cand, scratch);
    return cand;
  };
  for (let d = 1; d <= 6; d++) {
    const cand = expand(frontier);
    const fresh = new Uint32Array(cand.length);
    let fn = 0, ai = 0, prev = 4294967295;
    for (let i = 0; i < cand.length; i++) {
      const k = cand[i];
      if (k === prev) continue;
      prev = k;
      while (ai < accK.length && accK[ai] < k) ai++;
      if (ai < accK.length && accK[ai] === k) continue;
      fresh[fn++] = k;
    }
    const newK = new Uint32Array(accK.length + fn);
    const newD = new Uint8Array(accK.length + fn);
    let i1 = 0, i2 = 0, o = 0;
    while (i1 < accK.length && i2 < fn) {
      if (accK[i1] < fresh[i2]) { newK[o] = accK[i1]; newD[o] = accD[i1]; i1++; }
      else { newK[o] = fresh[i2]; newD[o] = d; i2++; }
      o++;
    }
    while (i1 < accK.length) { newK[o] = accK[i1]; newD[o] = accD[i1]; i1++; o++; }
    while (i2 < fn) { newK[o] = fresh[i2]; newD[o] = d; i2++; o++; }
    accK = newK; accD = newD;
    frontier = fresh.subarray(0, fn);
  }
  const slices = [], gdists = [];
  let curTf = -1;
  for (let i = 0; i < accK.length; i++) {
    const k = accK[i];
    const tf = (k / 495) | 0;
    if (tf !== curTf) { if (curTf >= 0) { slices.push(65535); gdists.push(0); } curTf = tf; tfIndex[tf] = slices.length; }
    slices.push(k % 495); gdists.push(accD[i]);
  }
  slices.push(65535); gdists.push(0);
  ballSlices = Uint16Array.from(slices);
  ballGroupDists = Uint8Array.from(gdists);
  const cand = expand(frontier);
  let ai = 0, prev = 4294967295;
  for (let i = 0; i < cand.length; i++) {
    const nk = cand[i];
    if (nk === prev) continue;
    prev = nk;
    while (ai < accK.length && accK[ai] < nk) ai++;
    if (ai < accK.length && accK[ai] === nk) continue;
    const k1 = (nk + 1) | 0;
    let h = Math.imul(nk + 1, 2654435761) >>> (32 - F7_BITS);
    while (f7Keys[h] !== 0 && f7Keys[h] !== k1) h = (h + 1) & F7_MASK;
    f7Keys[h] = k1;
  }
}
function ballLookup(twist, flip, slice) {
  let i = tfIndex[twist * 2048 + flip];
  if (i >= 0) {
    while (true) {
      const s = ballSlices[i];
      if (s === slice) return ballGroupDists[i];
      if (s > slice) break;
      i++;
    }
  }
  const key = (twist * 2048 + flip) * 495 + slice;
  const k1 = (key + 1) | 0;
  let h = Math.imul(key + 1, 2654435761) >>> (32 - F7_BITS);
  while (true) {
    const k = f7Keys[h];
    if (k === 0) return -1;
    if (k === k1) return 7;
    h = (h + 1) & F7_MASK;
  }
}
/** Phase-1 lower bound: exact dist-to-G1 within 6 (ball), else max(dist1, 7) when dist1<=6. */
function bound1(flip, twist, slice) {
  const d = dist1(flip, twist, slice);
  if (d > BALL_DEPTH) return d;
  const b = ballLookup(twist, flip, slice);
  return b >= 0 ? b : BALL_DEPTH + 1;
}

// ---------------------------------------------------------------- views (rev2's relabellings)
const NORMALS = { U: [0, 1, 0], R: [1, 0, 0], F: [0, 0, 1], D: [0, -1, 0], L: [-1, 0, 0], B: [0, 0, -1] };
function posOf(face, r, c) {
  switch (face) {
    case 'U': return [-1 + c, 1, -1 + r];
    case 'R': return [1, 1 - r, 1 - c];
    case 'F': return [-1 + c, 1 - r, 1];
    case 'D': return [-1 + c, -1, 1 - r];
    case 'L': return [-1, 1 - r, -1 + c];
    case 'B': return [1 - c, 1 - r, -1];
  }
}
const keyOf = (p, n) => p.join(',') + '|' + n.join(',');
const IDX_OF = new Map();
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++)
  IDX_OF.set(keyOf(posOf(FACES[f], r, c), NORMALS[FACES[f]]), f * 9 + r * 3 + c);
const matVec = (m, v) => [m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2], m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2], m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2]];
const transpose = (m) => [[m[0][0], m[1][0], m[2][0]], [m[0][1], m[1][1], m[2][1]], [m[0][2], m[1][2], m[2][2]]];
const ROT_MATS = { id: [[1, 0, 0], [0, 1, 0], [0, 0, 1]], z90: [[0, -1, 0], [1, 0, 0], [0, 0, 1]], x90: [[1, 0, 0], [0, 0, -1], [0, 1, 0]] };
const AXES = ['id', 'z90', 'x90'];
const VIEWS = {};
for (const name of AXES) {
  const R = ROT_MATS[name], Ri = transpose(R);
  const perm = new Array(54);
  for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    const i = f * 9 + r * 3 + c;
    perm[i] = IDX_OF.get(keyOf(matVec(Ri, posOf(FACES[f], r, c)), matVec(Ri, NORMALS[FACES[f]])));
  }
  const letterMap = {};
  for (const f of FACES) letterMap[f] = FACES[[...FACES].findIndex((g) => NORMALS[g].join() === matVec(R, NORMALS[f]).join())];
  const faceMap = {};
  for (const f of FACES) faceMap[letterMap[f]] = f;
  VIEWS[name] = { perm, letterMap, faceMap };
}
function relabel(s, name) { const { perm, letterMap } = VIEWS[name]; let out = ''; for (let i = 0; i < 54; i++) out += letterMap[s[perm[i]]]; return out; }
function mapMovesBack(moves, name) { const { faceMap } = VIEWS[name]; return moves.map((m) => FACES.indexOf(faceMap[FACES[(m / 3) | 0]]) * 3 + (m % 3)); }
function invertCube(c) {
  const inv = new Cube();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}
function invertMoves(moves) { return moves.slice().reverse().map((m) => ((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3))); }

// ---------------------------------------------------------------- pass B search
// Resumable improvement search: each (cube, view) state is an explicit DFS stack over
// phase-1 depth d1 ascending from the view's LB, so the driver can run small node
// slices round-robin across views without re-enumerating cut subtrees. Traversal matches
// a recursive DFS with child pre-checks and dist1 ordering at shallow depth; node
// counting is deterministic; bestLen is read fresh each slice.
function makeSearchState(cube) {
  const flip0 = COORD.flip.get(cube), twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube), slice0 = (frtobr0 / 24) | 0;
  let d0 = T.sliceFlip[495 * flip0 + slice0];
  { const x = T.sliceTwist[495 * twist0 + slice0]; if (x > d0) d0 = x; const y = T.tfp[twist0 * 2048 + flip0]; if (y > d0) d0 = y; }
  const sM = [], sF = [], sT = [], sS = [], sC = [], sB = [];
  for (let g = 0; g < 24; g++) { sM.push(new Int32Array(18)); sF.push(new Int32Array(18)); sT.push(new Int32Array(18)); sS.push(new Int32Array(18)); sC.push(new Int32Array(18)); sB.push(new Int32Array(18)); }
  return {
    cube, flip0, twist0, frtobr0, slice0,
    parity0: cornerParity(cube),
    urftodlf0: COORD.URFtoDLF.get(cube), urtoul0: COORD.URtoUL.get(cube), ubtodf0: COORD.UBtoDF.get(cube),
    cp0: enc8(cube.cp), d0, d1: d0, sp: 0, exhausted: false, bestPot: 99,
    path: new Int8Array(64),
    epScratch: new Array(12), epTmp: new Array(12),
    sM, sF, sT, sS, sC, sB,
    stG: new Int32Array(24), stNk: new Int32Array(24), stKi: new Int32Array(24),
  };
}

// Runs one slice. Returns a solution (length < bestLen) or null; st.nodes counts nodes.
// Phase-2 runs to completion inside a slice (small trees), so a slice may overshoot
// sliceCap by one phase-2 tree.
function runSlice(S, bestLen, sliceCap, st) {
  const cube = S.cube;
  let found = null;
  const sliceStart = st.nodes;

  function phase2(path, depth, togo, urtodf, urftodlf, frtobr, parity, urtoul, ubtodf, cp8, ud8, d2, last) {
    st.nodes++;
    if (togo === 0) return d2 === 0;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const nfr = T.FRtoBR[frtobr * 18 + m];
      const ncp = cpMove[cp8 * 18 + m], nud = udMove[ud8 * 18 + m];
      const npar = PARITY_MOVE[parity][m];
      const nur = T.URtoDF[urtodf * 18 + m], nuf = T.URFtoDLF[urftodlf * 18 + m], nul = T.URtoUL[urtoul * 18 + m], nub = T.UBtoDF[ubtodf * 18 + m];
      const nd2 = Math.max(dist2base(nur, nuf, nfr, npar, nul, nub), cornerSlice2[ncp * 24 + nfr], udSlice2[nud * 24 + nfr]);
      if (nd2 > togo - 1) continue;
      path[depth] = m;
      if (phase2(path, depth + 1, togo - 1, nur, nuf, nfr, npar, nul, nub, ncp, nud, nd2, (m / 3) | 0)) return true;
    }
    return false;
  }

  function leaf(d1, cp8, last) {
    const path = S.path;
    let urftodlf = S.urftodlf0, frtobr = S.frtobr0, parity = S.parity0, urtoul = S.urtoul0, ubtodf = S.ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.URFtoDLF[urftodlf * 18 + m]; frtobr = T.FRtoBR[frtobr * 18 + m]; parity = PARITY_MOVE[parity][m];
      urtoul = T.URtoUL[urtoul * 18 + m]; ubtodf = T.UBtoDF[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    if (urtodf < 0) return false;
    const epScratch = S.epScratch, epTmp = S.epTmp;
    for (let i = 0; i < 12; i++) epScratch[i] = cube.ep[i];
    for (let i = 0; i < d1; i++) {
      const f = BASIC[(path[i] / 3) | 0];
      for (let k = 0; k <= path[i] % 3; k++) {
        for (let to = 0; to < 12; to++) epTmp[to] = epScratch[f.ep[to]];
        for (let to = 0; to < 12; to++) epScratch[to] = epTmp[to];
      }
    }
    const ud8 = enc8(epScratch);
    const d2min = Math.max(dist2base(urtodf, urftodlf, frtobr, parity, urtoul, ubtodf), cornerSlice2[cp8 * 24 + frtobr], udSlice2[ud8 * 24 + frtobr]);
    if (d1 + d2min < S.bestPot) S.bestPot = d1 + d2min;
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(path, d1, d2, urtodf, urftodlf, frtobr, parity, urtoul, ubtodf, cp8, ud8, d2min, last)) { found = Array.from(path.subarray(0, d1 + d2)); return true; }
    }
    return false;
  }

  function enter(S, g, flip, twist, slice, cp8, d, last) {
    st.nodes++;
    const d1 = S.d1;
    let b = d;
    if (d <= BALL_DEPTH && d1 - g <= BALL_DEPTH) { const bb = ballLookup(twist, flip, slice); b = bb >= 0 ? bb : BALL_DEPTH + 1; }
    if (b > d1 - g) return 0;
    const cd0 = cpermDist[cp8];
    if (g + (b > cd0 ? b : cd0) >= bestLen) return 0;
    if (g === d1) {
      if (d === 0 && (d1 === 0 || !IN_MOVES2[S.path[d1 - 1]])) { if (leaf(d1, cp8, last)) return 2; }
      return 0;
    }
    const mM = S.sM[g], mF = S.sF[g], mT = S.sT[g], mS = S.sS[g], mC = S.sC[g], mB = S.sB[g];
    const next = NEXT1[last];
    const rem = d1 - g - 1;
    const fb = flip * 18, tb = twist * 18, sb = slice * 18, cb = cp8 * 18;
    let n = 0;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const nf = T.flip[fb + m], nt = T.twist[tb + m], ns = sliceMove[sb + m];
      let nd = T.sliceTwist[495 * nt + ns];
      { const y = T.tfp[nt * 2048 + nf]; if (y > nd) nd = y; }
      if (nd > rem) continue;
      const ncp = cpMove[cb + m];
      const cd = cpermDist[ncp];
      if (g + 1 + (nd > cd ? nd : cd) >= bestLen) continue;
      mM[n] = m; mF[n] = nf; mT[n] = nt; mS[n] = ns; mC[n] = ncp; mB[n] = nd; n++;
    }
    if (g < 5) {
      for (let i = 1; i < n; i++) {
        let j = i;
        while (j > 0 && mB[j - 1] > mB[j]) {
          let t;
          t = mM[j]; mM[j] = mM[j - 1]; mM[j - 1] = t; t = mF[j]; mF[j] = mF[j - 1]; mF[j - 1] = t;
          t = mT[j]; mT[j] = mT[j - 1]; mT[j - 1] = t; t = mS[j]; mS[j] = mS[j - 1]; mS[j - 1] = t;
          t = mC[j]; mC[j] = mC[j - 1]; mC[j - 1] = t; t = mB[j]; mB[j] = mB[j - 1]; mB[j - 1] = t; j--;
        }
      }
    }
    S.stG[S.sp] = g; S.stNk[S.sp] = n; S.stKi[S.sp] = 0; S.sp++;
    return 1;
  }

  const stG = S.stG, stNk = S.stNk, stKi = S.stKi;
  while (true) {
    if (S.sp === 0) {
      if (S.d1 >= bestLen) { S.exhausted = true; return null; }
      const r = enter(S, 0, S.flip0, S.twist0, S.slice0, S.cp0, S.d0, 6);
      if (r === 2) return found;
      if (r === 0) { S.d1++; continue; }
    }
    if (st.nodes - sliceStart >= sliceCap) return null;
    const top = S.sp - 1;
    if (stKi[top] >= stNk[top]) {
      S.sp--;
      if (S.sp === 0) S.d1++;
      continue;
    }
    const g = stG[top];
    const mM = S.sM[g], mF = S.sF[g], mT = S.sT[g], mS = S.sS[g], mC = S.sC[g], mB = S.sB[g];
    const i = stKi[top]++;
    S.path[g] = mM[i];
    const r = enter(S, g + 1, mF[i], mT[i], mS[i], mC[i], mB[i], (mM[i] / 3) | 0);
    if (r === 2) return found;
  }
}

// ---------------------------------------------------------------- driver
function solvePassA(cube) {
  const base = cube.toFacelets();
  const candidates = [];
  const viewLens = new Map();
  for (const axis of AXES) {
    const rotated = Cube.fromFacelets(relabel(base, axis));
    if (rotated === null) continue;
    for (const inv of [false, true]) {
      const target = inv ? invertCube(rotated) : rotated;
      const { moves } = solve(target, { maxLength: 22, nodes: PASS_A_NODES_PER_VIEW });
      viewLens.set(axis + (inv ? '-inv' : ''), moves ? moves.length : 99);
      if (!moves) continue;
      let m = mapMovesBack(moves, axis);
      if (inv) m = invertMoves(m);
      candidates.push(m);
    }
  }
  candidates.sort((a, b) => a.length - b.length);
  for (const m of candidates) {
    const check = cube.clone();
    check.apply(m);
    if (check.isSolved()) return { moves: m, viewLens };
  }
  const fb = solve(cube, { maxLength: 22, first: true, nodes: 100000000 });
  if (fb.moves) {
    const check = cube.clone();
    check.apply(fb.moves);
    if (check.isSolved()) return { moves: fb.moves, viewLens };
  }
  return { moves: [], viewLens };
}

const ids = readdirSync(I).sort();
const jobs = [];
for (const id of ids) {
  let cube = null;
  try { cube = Cube.fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim()); } catch { cube = null; }
  if (cube === null) { jobs.push({ id, moves: [] }); continue; }
  const { moves: incumbent, viewLens } = solvePassA(cube);
  const base = cube.toFacelets();
  const views = [];
  for (const axis of AXES) {
    const rotated = Cube.fromFacelets(relabel(base, axis));
    if (rotated === null) continue;
    for (const inv of [false, true]) {
      const target = inv ? invertCube(rotated) : rotated;
      const LB = bound1(COORD.flip.get(target), COORD.twist.get(target), (COORD.FRtoBR.get(target) / 24) | 0);
      views.push({ axis, inv, target, LB, passA: viewLens.get(axis + (inv ? '-inv' : '')) ?? 99 });
    }
  }
  views.sort((a, b) => (a.passA - b.passA) || (a.LB - b.LB));
  const LB = views.length ? views[0].LB : 0;
  jobs.push({ id, cube, moves: incumbent, views, LB, unfinished: [] });
}

// Pass B: resumable per-(cube, view) search states. Sweep 1 gives each cube a pool
// share proportional to its gain (incumbent - LB); within a cube, view states take
// round-robin slices so no single view starves the others. Sweep 2 redistributes any
// leftover pool to cubes still above their LB, in gain order.
let pool = PASS_B_POOL;
const active = jobs.filter((j) => j.cube && j.moves.length > j.LB).sort((a, b) => (b.moves.length - b.LB) - (a.moves.length - a.LB));
for (const job of active) job.states = job.views.map((v) => makeSearchState(v.target));
// Two sweeps of deficit-proportional cube budgets. Within a cube, view states take
// round-robin slices with a rotating start offset so no view systematically loses the
// last partial cycle. Sweep 2 recomputes deficits from current incumbents, redirecting
// budget away from cubes that already improved.
const deficitOf = (j) => {
  const par = j.LB + 7, L = j.moves.length;
  const pts = (len) => 200 + 800 * Math.min(1, par / len) ** 2;
  const minPot = Math.min(...j.states.map((S) => S.bestPot));
  const opt = Math.min(j.LB + 8, minPot + 1);
  return Math.max(1, pts(opt) - pts(L));
};
function runCube(job, budget) {
  let spent = 0;
  const nv = job.views.length;
  job.rot = ((job.rot || 0) + 1) % nv;
  while (spent < budget && job.moves.length > job.LB) {
    let ran = false;
    {
      for (let k = 0; k < nv && spent < budget; k++) {
        const vi = (job.rot + k) % nv;
        const S = job.states[vi];
        if (S.exhausted) continue;
        ran = true;
        const st = { nodes: 0 };
        const sol = runSlice(S, job.moves.length, Math.min(SLICE_NODES, budget - spent), st);
        spent += st.nodes;
        if (sol) {
          const v = job.views[vi];
          let m = mapMovesBack(sol, v.axis);
          if (v.inv) m = invertMoves(m);
          const check = job.cube.clone();
          check.apply(m);
          if (check.isSolved() && m.length < job.moves.length) {
            job.moves = m;
          }
        }
      }
    }
    if (!ran) break;
  }
  return spent;
}
let sweepIdx = 0;
for (const sweepFrac of [0.35, 0.65, 0.85, 1]) {
  sweepIdx++;
  const sweepPool = sweepFrac === 1 ? pool : Math.floor(PASS_B_POOL * sweepFrac) - (PASS_B_POOL - pool);
  const live = active.filter((j) => j.moves.length > j.LB);
  const totalW = live.reduce((s, j) => s + deficitOf(j) ** 1.5, 0) || 1;
  // Budget floors from sweep 2 on: cubes with real points at stake get a minimum
  // slice so cheap finds in one view are not starved by proportional dilution.
  const budgets = live.map((j) => {
    const prop = Math.floor(sweepPool * deficitOf(j) ** 1.5 / totalW);
    const gm = j.moves.length - Math.min(j.LB + 8, Math.min(...j.states.map((S) => S.bestPot)) + 1);
    const floor = sweepIdx < 2 ? 0 : deficitOf(j) >= 140 ? (gm <= 2 ? 1500000 : 1250000) : deficitOf(j) >= 100 ? 1000000 : 0;
    return Math.max(prop, floor);
  });
  const sumB = budgets.reduce((s, x) => s + x, 0);
  const scale = sumB > sweepPool ? sweepPool / sumB : 1;
  const order = live.map((j, i) => i).sort((a, b) => deficitOf(live[b]) - deficitOf(live[a]));
  for (const li of order) {
    if (pool <= 0) break;
    const budget = Math.min(pool, Math.floor(budgets[li] * scale));
    pool -= runCube(live[li], budget);
  }
}

for (const job of jobs) {
  mkdirSync(join(O, job.id), { recursive: true });
  writeFileSync(join(O, job.id, 'solution.txt'), job.moves.map(moveName).join(' ') + '\n');
}
