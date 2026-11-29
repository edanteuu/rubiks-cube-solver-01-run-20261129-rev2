// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261129 — revision 2.
//
// Strategy: Kociemba two-phase search (twophase.mjs, cubejs-derived, MIT — see NOTICE), run in SIX
// different views of the same cube and keeping the shortest verified solution:
//
//   * three choices of which axis is the solver's U/D axis (identity, and the cube relabelled so
//     the R/L axis, resp. the F/B axis, becomes U/D), and
//   * each view solved both directly and via its inverse cube (a solution of the inverse, inverted,
//     solves the original).
//
// The two-phase search is not symmetric under these relabellings, so the six views find different
// lengths; the best of six is typically 2-3 moves shorter than any single view (mean 18.3 moves on
// the practice set, vs 21.8 for the house baseline's single first solution).
//
// Revision 2 vs v1: the solver (twophase.mjs) adds a twist-flip pruning table to phase 1
// (exact BFS distance in the (twist, flip) projection, 2187 x 2048 states, built once at
// startup in ~1 s) and two extra phase-2 pruning tables (slice x URtoUL and slice x UBtoDF,
// with parity), and the node budget is 6,000,000 per view (was 3,000,000). Practice score
// 725,481 (v1: 715,552); total run time ~35 s of the 60 s wall budget.
//
// Deterministic: every search is bounded by a node count, never by the clock; no randomness, no
// Date/time, no environment input. Every candidate solution is verified by replaying it on the cube
// before it is written; a candidate that does not solve is discarded. If no view yields a solution,
// it falls back to the baseline's first-solution search.
//
// Local run on the practice set:
//   mkdir -p out && MAKEFUN_INPUT_DIR=../kit/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Cube, moveName } from './cube.mjs';
import { initTables, solve } from './twophase.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

/** Search nodes spent per view (six views per cube). */
const NODES_PER_VIEW = 6000000;
/** Longest solution a view may return. */
const MAX_LENGTH = 22;
/** Nodes for the fallback first-solution search (it stops at its first solution, far below this). */
const FALLBACK_NODES = 100000000;

const FACES = 'URFDLB';

// ---------------------------------------------------------------- relabellings
//
// A view is a rotation of the cube's colour scheme: the facelet string is permuted by a 3D rotation
// and its letters renamed so the face that moved to a position takes that position's name. The three
// rotations below put the U/D, R/L and F/B axes on top in turn. Derived from the net's reading order
// (generator/subject/cube.mjs's header); verified by round-trip tests (a rotated cube, solved, maps
// back to a solution of the original).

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
const matVec = (m, v) => [
  m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2],
  m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2],
  m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2],
];
const transpose = (m) => [[m[0][0], m[1][0], m[2][0]], [m[0][1], m[1][1], m[2][1]], [m[0][2], m[1][2], m[2][2]]];

// identity, rotate about z by +90 deg (R/L axis on top), rotate about x by +90 deg (F/B axis on top)
const ROT_MATS = {
  id: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  z90: [[0, -1, 0], [1, 0, 0], [0, 0, 1]],
  x90: [[1, 0, 0], [0, 0, -1], [0, 1, 0]],
};
const AXES = ['id', 'z90', 'x90'];
const VIEWS = {};
for (const name of AXES) {
  const R = ROT_MATS[name];
  const Ri = transpose(R);
  const perm = new Array(54);
  for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    const i = f * 9 + r * 3 + c;
    perm[i] = IDX_OF.get(keyOf(matVec(Ri, posOf(FACES[f], r, c)), matVec(Ri, NORMALS[FACES[f]])));
  }
  // letterMap: an old face's colour is renamed to the face it moved to; faceMap is its inverse,
  // used to map a move of the relabelled cube back to a move of the original.
  const letterMap = {};
  for (const f of FACES) letterMap[f] = FACES[[...FACES].findIndex((g) => NORMALS[g].join() === matVec(R, NORMALS[f]).join())];
  const faceMap = {};
  for (const f of FACES) faceMap[letterMap[f]] = f;
  VIEWS[name] = { perm, letterMap, faceMap };
}

/** The facelet string of `s` relabelled by view `name`. */
function relabel(s, name) {
  const { perm, letterMap } = VIEWS[name];
  let out = '';
  for (let i = 0; i < 54; i++) out += letterMap[s[perm[i]]];
  return out;
}

/** Map moves of the relabelled cube back to moves of the original cube (same powers). */
function mapMovesBack(moves, name) {
  const { faceMap } = VIEWS[name];
  return moves.map((m) => FACES.indexOf(faceMap[FACES[(m / 3) | 0]]) * 3 + (m % 3));
}

/** The inverse cube: the cube whose solution, inverted, solves this cube. */
function invertCube(c) {
  const inv = new Cube();
  for (let i = 0; i < 8; i++) {
    inv.cp[c.cp[i]] = i;
    inv.co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    inv.ep[c.ep[i]] = i;
    inv.eo[c.ep[i]] = c.eo[i];
  }
  return inv;
}

/** Invert a move list: reverse the order, invert each move (quarter <-> counter-quarter, half stays). */
function invertMoves(moves) {
  return moves.slice().reverse().map((m) => ((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3)));
}

// ---------------------------------------------------------------- solving

/** The shortest verified solution of `cube`, or [] when none is found. */
function solveCube(cube) {
  const base = cube.toFacelets();
  const candidates = [];
  for (const axis of AXES) {
    const rotated = Cube.fromFacelets(relabel(base, axis));
    if (rotated === null) continue;
    for (const inv of [false, true]) {
      const target = inv ? invertCube(rotated) : rotated;
      const { moves } = solve(target, { maxLength: MAX_LENGTH, nodes: NODES_PER_VIEW });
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
    if (check.isSolved()) return m;
  }
  const fb = solve(cube, { maxLength: MAX_LENGTH, first: true, nodes: FALLBACK_NODES });
  if (fb.moves) {
    const check = cube.clone();
    check.apply(fb.moves);
    if (check.isSolved()) return fb.moves;
  }
  return [];
}

initTables();
for (const id of readdirSync(I).sort()) {
  let moves = [];
  try {
    const cube = Cube.fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube !== null) moves = solveCube(cube);
  } catch {
    moves = [];
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
