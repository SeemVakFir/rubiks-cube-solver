// Rubik's Cube solver for make.fun's rubiks-cube-solver-01 (Node 22, plain JS in a .ts file).
//
// Method: Kociemba's two-phase algorithm with length-targeted search.
//   Phase 1 brings the cube into the subgroup H = <U, D, R2, L2, F2, B2> (edges and corners
//   oriented, slice edges in the slice), guided by (twist, slice) and (flip, slice) pruning
//   tables. Phase 2 solves inside H, guided by (cornerPerm, sliceEdgePerm) and
//   (edgePerm, sliceEdgePerm) pruning tables. Instead of stopping at the first solution, the
//   search is run against a descending total-length target, enumerating phase-1 completions
//   and letting phase 2 use only the moves the target leaves (plus one when its first move
//   merges with phase 1's last). The cube is attacked from several views (identity, inverse,
//   and two whole-cube reorientations, each also inverted) under one deterministic node
//   budget; the shortest reduced sequence wins. The program reads no clock and no random
//   source: identical inputs give byte-identical outputs.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

// ---------------------------------------------------------------- cubie model
// Corners URF UFL ULB UBR DFR DLF DBL DRB = 0..7; edges UR UF UL UB DR DF DL DB FR FL BL BR = 0..11.
// A move index is face * 3 + power, faces U R F D L B = 0..5, power 0 = quarter clockwise,
// 1 = half turn, 2 = quarter counter-clockwise (the half-turn metric).
const FACE_NAME = 'URFDLB';
const POW_SUFFIX = ['', '2', "'"];
export const moveName = (m) => FACE_NAME[(m / 3) | 0] + POW_SUFFIX[m % 3];
const invMove = (m) => ((m / 3) | 0) * 3 + [2, 1, 0][m % 3];

// The six clockwise quarter turns as cubie permutations / orientation deltas.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// c = a after b, in the checker's multiply convention.
function mulCubie(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const j = b.cp[i]; cp[i] = a.cp[j]; co[i] = (a.co[j] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = b.ep[i]; ep[i] = a.ep[j]; eo[i] = (a.eo[j] + b.eo[i]) & 1; }
  return { cp, co, ep, eo };
}
const IDENTITY = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
const MOVE_CUBIE = [];
for (let f = 0; f < 6; f++) {
  const q = BASIC[f], h = mulCubie(q, q), c = mulCubie(h, q);
  MOVE_CUBIE.push(q, h, c);
}

// Apply move m to a mutable state {cp, co, ep, eo} (typed or plain arrays).
export function applyMoveInPlace(s, m) {
  const mc = MOVE_CUBIE[m];
  const cp = s.cp, co = s.co, ep = s.ep, eo = s.eo;
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 8; i++) { const j = mc.cp[i]; ncp[i] = cp[j]; nco[i] = (co[j] + mc.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = mc.ep[i]; nep[i] = ep[j]; neo[i] = (eo[j] + mc.eo[i]) & 1; }
  for (let i = 0; i < 8; i++) { cp[i] = ncp[i]; co[i] = nco[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = nep[i]; eo[i] = neo[i]; }
}

// ---------------------------------------------------------------- facelets
const fIdx = (face, n) => 9 * FACE_NAME.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fIdx('U', 9), fIdx('R', 1), fIdx('F', 3)], [fIdx('U', 7), fIdx('F', 1), fIdx('L', 3)],
  [fIdx('U', 1), fIdx('L', 1), fIdx('B', 3)], [fIdx('U', 3), fIdx('B', 1), fIdx('R', 3)],
  [fIdx('D', 3), fIdx('F', 9), fIdx('R', 7)], [fIdx('D', 1), fIdx('L', 9), fIdx('F', 7)],
  [fIdx('D', 7), fIdx('B', 9), fIdx('L', 7)], [fIdx('D', 9), fIdx('R', 9), fIdx('B', 7)],
];
const EDGE_FACELET = [
  [fIdx('U', 6), fIdx('R', 2)], [fIdx('U', 8), fIdx('F', 2)], [fIdx('U', 4), fIdx('L', 2)], [fIdx('U', 2), fIdx('B', 2)],
  [fIdx('D', 6), fIdx('R', 8)], [fIdx('D', 2), fIdx('F', 8)], [fIdx('D', 4), fIdx('L', 8)], [fIdx('D', 8), fIdx('B', 8)],
  [fIdx('F', 6), fIdx('R', 4)], [fIdx('F', 4), fIdx('L', 6)], [fIdx('B', 6), fIdx('L', 4)], [fIdx('B', 4), fIdx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

export function fromFacelets(s) {
  if (typeof s !== 'string' || s.length !== 54) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const cols = CORNER_FACELET[i].map((ix) => s[ix]);
    let found = -1, ori = 0;
    for (let c = 0; c < 8; c++) {
      const cc = CORNER_COLOR[c];
      if (cols.includes(cc[0]) && cols.includes(cc[1]) && cols.includes(cc[2])) { found = c; break; }
    }
    if (found < 0) return null;
    for (let j = 0; j < 3; j++) if (cols[j] === 'U' || cols[j] === 'D') ori = j;
    cp[i] = found; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const cols = EDGE_FACELET[i].map((ix) => s[ix]);
    let found = -1;
    for (let c = 0; c < 12; c++) {
      const cc = EDGE_COLOR[c];
      if ((cols[0] === cc[0] && cols[1] === cc[1]) || (cols[0] === cc[1] && cols[1] === cc[0])) { found = c; break; }
    }
    if (found < 0) return null;
    ep[i] = found;
    // Orientation in this cube model is purely positional: 0 when the cubie's first-listed
    // colour sits on the position's first-listed facelet, 1 when swapped.
    eo[i] = cols[0] === EDGE_COLOR[found][0] ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

export function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 8; i++) {
    const cub = CORNER_COLOR[c.cp[i]], o = c.co[i];
    for (let j = 0; j < 3; j++) out[CORNER_FACELET[i][j]] = cub[(j - o + 3) % 3];
  }
  for (let i = 0; i < 12; i++) {
    const cub = EDGE_COLOR[c.ep[i]], o = c.eo[i];
    for (let j = 0; j < 2; j++) out[EDGE_FACELET[i][j]] = cub[(j - o + 2) % 2];
  }
  for (let f = 0; f < 6; f++) out[9 * f + 4] = FACE_NAME[f];
  return out.join('');
}

export function invertCubie(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------- coordinates
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM.push([]); for (let k = 0; k <= 4; k++) BINOM[n].push(n < k ? 0 : k === 0 ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]); }

const twistOf = (co) => { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; };
const flipOf = (eo) => { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; };
function sliceOf(ep) {
  let coord = 0, k = 0;
  for (let p = 0; p < 12; p++) if (ep[p] >= 8) { k++; coord += BINOM[p][k]; }
  return coord;
}
const SLICE_HOME = sliceOf(IDENTITY.ep); // 494 in this encoding
function permCoord8(p) { // Lehmer code of a permutation of 0..7 held in p[0..7]
  let v = 0;
  for (let i = 0; i < 7; i++) { let cnt = 0; for (let j = i + 1; j < 8; j++) if (p[j] < p[i]) cnt++; v = v * (8 - i) + cnt; }
  return v;
}
function permCoord4(p) { // Lehmer code of a permutation of 0..3 held in p[0..3]
  let v = 0;
  for (let i = 0; i < 3; i++) { let cnt = 0; for (let j = i + 1; j < 4; j++) if (p[j] < p[i]) cnt++; v = v * (4 - i) + cnt; }
  return v;
}
function unrankPerm(n, coord, base) { // permutation of base..base+n-1 with the given Lehmer code
  const elems = []; for (let i = 0; i < n; i++) elems.push(base + i);
  const out = new Array(n); let c = coord;
  const facts = [1, 1, 2, 6, 24, 120, 720, 5040];
  for (let i = 0; i < n; i++) { const f = facts[n - 1 - i]; const ix = (c / f) | 0; c -= ix * f; out[i] = elems.splice(ix, 1)[0]; }
  return out;
}
function slicePositions(coord) { // the 4 positions of the slice edges for a slice coordinate
  const pos = [];
  let c = coord, k = 4;
  for (let p = 11; p >= 0 && k > 0; p--) { if (c >= BINOM[p][k]) { pos.push(p); c -= BINOM[p][k]; k--; } }
  return pos.reverse();
}

// ---------------------------------------------------------------- tables
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_PERM8 = 40320, N_PERM4 = 24;
let twistMove, flipMove, sliceMove, cpMove, epMove, seMove;
let pruneTS, pruneFS, pruneCPSE, pruneEPSE;
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2

function buildCoordMove(size, representative, readCoord) {
  const table = new Uint16Array(size * 18);
  for (let coord = 0; coord < size; coord++) {
    const rep = representative(coord);
    for (let m = 0; m < 18; m++) table[coord * 18 + m] = readCoord(mulCubie(rep, MOVE_CUBIE[m]));
  }
  return table;
}
function bfsPairs(sizeA, sizeB, moveA, moveB, moves, startA, startB) {
  const dist = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  const start = startA * sizeB + startB;
  dist[start] = 0; queue[tail++] = start;
  while (head < tail) {
    const cur = queue[head++];
    const a = (cur / sizeB) | 0, b = cur % sizeB, d = dist[cur] + 1;
    for (let mi = 0; mi < moves.length; mi++) {
      const m = moves[mi];
      const na = moveA[a * 18 + m], nb = moveB[b * 18 + m];
      const nix = na * sizeB + nb;
      if (dist[nix] === 255) { dist[nix] = d; queue[tail++] = nix; }
    }
  }
  return dist;
}
const ALL_MOVES = Array.from({ length: 18 }, (_, i) => i);

export function initTables() {
  if (twistMove) return;
  twistMove = buildCoordMove(N_TWIST, (coord) => {
    const co = new Array(8).fill(0); let c = coord, sum = 0;
    for (let i = 6; i >= 0; i--) { co[i] = c % 3; sum += co[i]; c = (c / 3) | 0; }
    co[7] = (3 - (sum % 3)) % 3;
    return { cp: IDENTITY.cp.slice(), co, ep: IDENTITY.ep.slice(), eo: IDENTITY.eo.slice() };
  }, (c) => twistOf(c.co));
  flipMove = buildCoordMove(N_FLIP, (coord) => {
    const eo = new Array(12).fill(0); let sum = 0;
    for (let i = 10; i >= 0; i--) { eo[i] = (coord >> (10 - i)) & 1; sum += eo[i]; }
    eo[11] = sum & 1;
    return { cp: IDENTITY.cp.slice(), co: IDENTITY.co.slice(), ep: IDENTITY.ep.slice(), eo };
  }, (c) => flipOf(c.eo));
  sliceMove = buildCoordMove(N_SLICE, (coord) => {
    const ep = new Array(12); const pos = slicePositions(coord);
    const inPos = new Set(pos);
    let si = 8, oi = 0;
    for (let p = 0; p < 12; p++) ep[p] = inPos.has(p) ? si++ : oi++;
    return { cp: IDENTITY.cp.slice(), co: IDENTITY.co.slice(), ep, eo: IDENTITY.eo.slice() };
  }, (c) => sliceOf(c.ep));
  // Phase-2 coordinate move tables, indexed by the 18-move numbering (only P2 entries used).
  const repCP = (coord) => ({ cp: unrankPerm(8, coord, 0), co: IDENTITY.co.slice(), ep: IDENTITY.ep.slice(), eo: IDENTITY.eo.slice() });
  const repEP = (coord) => { const ep = unrankPerm(8, coord, 0).concat([8, 9, 10, 11]); return { cp: IDENTITY.cp.slice(), co: IDENTITY.co.slice(), ep, eo: IDENTITY.eo.slice() }; };
  const repSE = (coord) => { const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(unrankPerm(4, coord, 8)); return { cp: IDENTITY.cp.slice(), co: IDENTITY.co.slice(), ep, eo: IDENTITY.eo.slice() }; };
  cpMove = buildCoordMove(N_PERM8, repCP, (c) => permCoord8(c.cp));
  epMove = buildCoordMove(N_PERM8, repEP, (c) => permCoord8(c.ep));
  seMove = buildCoordMove(N_PERM4, repSE, (c) => permCoord4([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]));
  pruneTS = bfsPairs(N_TWIST, N_SLICE, twistMove, sliceMove, ALL_MOVES, 0, SLICE_HOME);
  pruneFS = bfsPairs(N_FLIP, N_SLICE, flipMove, sliceMove, ALL_MOVES, 0, SLICE_HOME);
  pruneCPSE = bfsPairs(N_PERM8, N_PERM4, cpMove, seMove, P2_MOVES, 0, 0);
  pruneEPSE = bfsPairs(N_PERM8, N_PERM4, epMove, seMove, P2_MOVES, 0, 0);
}

// ---------------------------------------------------------------- search
// Shared deterministic budget: a plain counter object {left} decremented per node visited.
function hPhase1(twist, slice, flip) {
  const a = pruneTS[twist * N_SLICE + slice], b = pruneFS[flip * N_SLICE + slice];
  return a > b ? a : b;
}
function hPhase2(cperm, eperm, se) {
  const a = pruneCPSE[cperm * N_PERM4 + se], b = pruneEPSE[eperm * N_PERM4 + se];
  return a > b ? a : b;
}

const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U R F D L B

// Phase-2 search on coordinates: proper IDA* — the bound rises from the heuristic to the
// limit, so the first completion found is a shortest one within the limit.
// firstFace >= 0 constrains the first move's face (the merge play in tryFinish).
function phase2Search(cperm, eperm, se, limit, firstFace, budget, out) {
  const path = [];
  const floor = budget.floor || 0;
  function dfs(cp, ep, s, depth, lastFace, isFirst) {
    if (budget.left <= floor) return false;
    budget.left--;
    if (cp === 0 && ep === 0 && s === 0) return true;
    if (depth === 0) return false;
    if (hPhase2(cp, ep, s) > depth) return false;
    for (let mi = 0; mi < P2_MOVES.length; mi++) {
      const m = P2_MOVES[mi], face = (m / 3) | 0;
      if (face === lastFace) continue;
      if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
      if (isFirst && firstFace >= 0 && face !== firstFace) continue;
      path.push(m);
      if (dfs(cpMove[cp * 18 + m], epMove[ep * 18 + m], seMove[s * 18 + m], depth - 1, face, false)) return true;
      path.pop();
      if (budget.left <= floor) return false;
    }
    return false;
  }
  const h0 = hPhase2(cperm, eperm, se);
  for (let bound = h0; bound <= limit; bound++) {
    path.length = 0;
    if (dfs(cperm, eperm, se, bound, -1, true)) { out.push(...path); return true; }
    if (budget.left <= floor) return false;
  }
  return false;
}

// One pass over phase-1 completions in increasing depth order (coordinates only — the
// endpoint's cubie state is rebuilt by replaying the path, which is far cheaper than
// maintaining it at every node). Each endpoint is finished by phase 2 within the moves
// the incumbent solution leaves, so the pass keeps improving the incumbent until the
// node budget runs out.
function solveVariant(state, budget) {
  const twist0 = twistOf(state.co), flip0 = flipOf(state.eo), slice0 = sliceOf(state.ep);
  const h1 = hPhase1(twist0, slice0, flip0);
  const path = [];
  const scratch = { cp: state.cp.slice(), co: state.co.slice(), ep: state.ep.slice(), eo: state.eo.slice() };
  let best = null;
  function tryFinish(d1) {
    for (let i = 0; i < 8; i++) { scratch.cp[i] = state.cp[i]; scratch.co[i] = state.co[i]; }
    for (let i = 0; i < 12; i++) { scratch.ep[i] = state.ep[i]; scratch.eo[i] = state.eo[i]; }
    for (const m of path) applyMoveInPlace(scratch, m);
    const cperm = permCoord8(scratch.cp);
    const eperm = permCoord8(scratch.ep);
    const se = permCoord4([scratch.ep[8] - 8, scratch.ep[9] - 8, scratch.ep[10] - 8, scratch.ep[11] - 8]);
    const h2 = hPhase2(cperm, eperm, se);
    const limit = (best === null ? 22 : best.length - 1) - d1;
    if (limit < 0) return;
    // While hunting for an improvement, cap each phase-2 attempt so one hard endpoint
    // cannot drink the whole budget; the first-solution search keeps the full budget.
    const saveFloor = budget.floor || 0;
    if (best !== null) budget.floor = Math.max(saveFloor, budget.left - 200000);
    const tail = [];
    if (h2 <= limit && phase2Search(cperm, eperm, se, limit, -1, budget, tail)) {
      const cand = reduceSeq(path.concat(tail));
      if (best === null || cand.length < best.length) best = cand;
      budget.floor = saveFloor;
      return;
    }
    if (d1 >= 1 && h2 <= limit + 1) {
      const tail2 = [];
      const lastFace = (path[path.length - 1] / 3) | 0;
      if (phase2Search(cperm, eperm, se, limit + 1, lastFace, budget, tail2)) {
        const cand = reduceSeq(path.concat(tail2));
        if (best === null || cand.length < best.length) best = cand;
      }
    }
    budget.floor = saveFloor;
  }
  function dfs(twist, flip, slice, depth, lastFace) {
    if (budget.left <= 0) return;
    budget.left--;
    if (hPhase1(twist, slice, flip) > depth) return;
    if (depth === 0) {
      if (twist === 0 && flip === 0 && slice === SLICE_HOME) tryFinish(path.length);
      return;
    }
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      if (lastFace >= 0 && face === OPP[lastFace] && face < lastFace) continue;
      path.push(m);
      dfs(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], depth - 1, face);
      path.pop();
      if (budget.left <= 0) return;
      if (best !== null && best.length <= 15) return;
    }
  }
  for (let d1 = h1; d1 <= 22; d1++) {
    if (budget.left <= 0) break;
    if (best !== null && (d1 >= best.length || best.length <= 15)) break;
    dfs(twist0, flip0, slice0, d1, -1);
  }
  return best;
}

// Merge adjacent same-face moves until stable (a merge can expose a new pair).
export function reduceSeq(seq) {
  const powQuarters = [1, 2, 3];
  let arr = seq.slice();
  let changed = true;
  while (changed) {
    changed = false;
    const out = [];
    for (let i = 0; i < arr.length; i++) {
      const m = arr[i], face = (m / 3) | 0;
      if (out.length && ((out[out.length - 1] / 3) | 0) === face) {
        const prev = out.pop();
        const q = (powQuarters[prev % 3] + powQuarters[m % 3]) % 4;
        if (q !== 0) out.push(face * 3 + [0, 0, 1, 2][q]);
        changed = true;
      } else out.push(m);
    }
    arr = out;
  }
  return arr;
}

// ------------------------------------------------- whole-cube reorientations
// A reorientation is a proper rotation R of the physical cube plus the induced renaming of
// face letters. rotX tips the cube forward (F goes to U); rotZ tips it right (R goes to U).
function faceletTransform(rot, rename) {
  // 3D frame per face: normal n and "up" u (toward row 0), right r = u x n.
  const N = { U: [0, 1, 0], R: [1, 0, 0], F: [0, 0, 1], D: [0, -1, 0], L: [-1, 0, 0], B: [0, 0, -1] };
  const U = { U: [0, 0, -1], R: [0, 1, 0], F: [0, 1, 0], D: [0, 0, 1], L: [0, 1, 0], B: [0, 1, 0] };
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const byNormal = {};
  for (const f of FACE_NAME) byNormal[N[f].join(',')] = f;
  const perm = new Array(54);
  for (const f of FACE_NAME) {
    const n = N[f], u = U[f], r = cross(u, n);
    for (let row = 0; row < 3; row++) for (let col = 0; col < 3; col++) {
      const pos = [n[0] + r[0] * (col - 1) + u[0] * (1 - row), n[1] + r[1] * (col - 1) + u[1] * (1 - row), n[2] + r[2] * (col - 1) + u[2] * (1 - row)];
      const np = rot(pos), nn = rot(n);
      const nf = byNormal[nn.join(',')];
      const nu = U[nf], nr = cross(nu, nn);
      const nrow = 1 - dot(np, nu), ncol = dot(np, nr) + 1;
      perm[9 * FACE_NAME.indexOf(nf) + nrow * 3 + ncol] = 9 * FACE_NAME.indexOf(f) + row * 3 + col;
    }
  }
  return (s) => {
    const out = new Array(54);
    for (let i = 0; i < 54; i++) out[i] = rename[s[perm[i]]];
    return out.join('');
  };
}
const ROTX = faceletTransform(([x, y, z]) => [x, z, -y], { U: 'B', R: 'R', F: 'U', D: 'F', L: 'L', B: 'D' });
const ROTZ = faceletTransform(([x, y, z]) => [-y, x, z], { U: 'L', R: 'U', F: 'F', D: 'R', L: 'D', B: 'B' });
// Move-face remap for a solution found in a reoriented frame: new-frame face g came from
// original face ROTX_BACK[g] / ROTZ_BACK[g].
const ROTX_BACK = { U: 'F', R: 'R', F: 'D', D: 'B', L: 'L', B: 'U' };
const ROTZ_BACK = { U: 'R', R: 'D', F: 'F', D: 'L', L: 'U', B: 'B' };
function remapMoves(seq, back) {
  return seq.map((m) => FACE_NAME.indexOf(back[FACE_NAME[(m / 3) | 0]]) * 3 + (m % 3));
}

// ---------------------------------------------------------------- solver entry
// Work is rationed by node counts, never by the clock, so the two graded executions agree
// byte for byte. A per-cube allowance is drawn from one global pool: the allowance is the
// pool divided by the cubes still to go, clamped to [3M, 20M] — easy cubes leave more for
// the hard ones, and the pool bounds the whole set's work no matter what is drawn.
const GLOBAL_NODE_BUDGET = 130000000;
const CUBE_ALLOWANCE_MIN = 3000000;
const CUBE_ALLOWANCE_MAX = 20000000;
const VARIANT_SHARES = [0.40, 0.25, 0.12, 0.09, 0.07, 0.07];
const globalPool = { left: GLOBAL_NODE_BUDGET };

export function solveCube(cubie, cubesLeft = 10) {
  const facelets = toFacelets(cubie);
  const variants = [];
  const push = (state, unmap) => variants.push({ state, unmap });
  push(cubie, (s) => s);
  push(invertCubie(cubie), (s) => s.slice().reverse().map(invMove));
  const rx = fromFacelets(ROTX(facelets));
  if (rx) { push(rx, (s) => remapMoves(s, ROTX_BACK)); push(invertCubie(rx), (s) => remapMoves(s.slice().reverse().map(invMove), ROTX_BACK)); }
  const rz = fromFacelets(ROTZ(facelets));
  if (rz) { push(rz, (s) => remapMoves(s, ROTZ_BACK)); push(invertCubie(rz), (s) => remapMoves(s.slice().reverse().map(invMove), ROTZ_BACK)); }
  const allowance = Math.max(CUBE_ALLOWANCE_MIN, Math.min(CUBE_ALLOWANCE_MAX, Math.floor(globalPool.left / Math.max(1, cubesLeft))));
  let best = null;
  let spent = 0;
  for (let v = 0; v < variants.length; v++) {
    if (best !== null && best.length <= 15) break;
    const cap = Math.floor(allowance * VARIANT_SHARES[v]);
    const budget = { left: cap };
    const sol = solveVariant(variants[v].state, budget);
    spent += cap - budget.left;
    if (sol !== null) {
      const mapped = reduceSeq(variants[v].unmap(sol));
      if (best === null || mapped.length < best.length) best = mapped;
    }
  }
  globalPool.left -= spent;
  return best;
}

// ---------------------------------------------------------------- driver
function main() {
  initTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  ids.forEach((id, ix) => {
    const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    let text = '\n';
    if (cube !== null) {
      const sol = solveCube(cube, ids.length - ix);
      if (sol !== null) text = sol.map(moveName).join(' ') + '\n';
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), text);
  });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main();
