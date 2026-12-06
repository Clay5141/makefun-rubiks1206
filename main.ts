// Rubik's cube solver: Herbert Kociemba's two-phase algorithm, written from
// scratch for the make.fun bounty (rubiks-cube-solver-01-run-20261206).
//
// Phase 1 drives a scrambled cube into the subgroup G1 = <U, D, R2, F2, L2, B2>
// (all corners and edges oriented, the four E-slice edges in their slice) with
// an iterative-deepening search over corner twist (2187), edge flip (2048) and
// the E-slice combination (495), bounded below by combined pruning tables
// (slice x twist, slice x flip) built once at startup. Phase 2 finishes inside
// G1 over the full corner permutation (40320), the permutation of the eight U/D
// edges (40320) and the E-slice permutation (24), bounded by two combined
// pruning tables (slice x edge, corner x slice). The search is driven by a
// deterministic node budget (never the wall clock), so two executions write
// identical bytes.
//
// Strategy per cube: one search finds a solution of at most 20 moves, then
// keeps hunting for 19 within the same node budget; longer caps only as
// defensive fallbacks. Budgets are hard-capped per cube so the whole set of
// 10 stays well inside the 60-second wall on one CPU.
//
// Node 22 runs this file as it is (plain JavaScript, standard library only).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const FACES = 'URFDLB';

// The six face turns as cubie permutations and orientation deltas. Corners are
// URF UFL ULB UBR DFR DLF DBL DRB (0..7); edges UR UF UL UB DR DF DL DB FR FL
// BL BR (0..11). A move is face * 3 + power (0 quarter, 1 half, 2 counter).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Facelet indices of each corner and edge position, in Kociemba's facelet order
// (faces U R F D L B, nine facelets each, row by row as seen from outside).
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
// Binomial coefficients C(n, k) for n < 12, k < 5, as a flat table.
const CNK = new Int32Array(12 * 5);
for (let n = 0; n < 12; n++) {
  CNK[n * 5 + 0] = 1;
  for (let k = 1; k < 5; k++) CNK[n * 5 + k] = k > n ? 0 : (CNK[(n - 1) * 5 + k - 1] + CNK[(n - 1) * 5 + k]);
}
const Cnk = (n, k) => (n < 0 || k < 0 || k > n ? 0 : CNK[n * 5 + k]);

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Scratch arrays shared by the in-place applies (table building is serial).
const _s8 = new Array(8);
const _s12 = new Array(12);
function applyCo(co, f) { const m = BASIC[f]; for (let i = 0; i < 8; i++) _s8[i] = (co[m.cp[i]] + m.co[i]) % 3; for (let i = 0; i < 8; i++) co[i] = _s8[i]; }
function applyEo(eo, f) { const m = BASIC[f]; for (let i = 0; i < 12; i++) _s12[i] = (eo[m.ep[i]] + m.eo[i]) % 2; for (let i = 0; i < 12; i++) eo[i] = _s12[i]; }
function applyCp(cp, f) { const m = BASIC[f]; for (let i = 0; i < 8; i++) _s8[i] = cp[m.cp[i]]; for (let i = 0; i < 8; i++) cp[i] = _s8[i]; }
function applyEp(ep, f) { const m = BASIC[f]; for (let i = 0; i < 12; i++) _s12[i] = ep[m.ep[i]]; for (let i = 0; i < 12; i++) ep[i] = _s12[i]; }
// Applies one quarter turn of face f to a whole cubie state (verification and
// phase-2 coordinate replay at phase-1 leaves).
function applyFaceFull(st, f) {
  const b = BASIC[f];
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 8; i++) { ncp[i] = st.cp[b.cp[i]]; nco[i] = (st.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = st.ep[b.ep[i]]; neo[i] = (st.eo[b.ep[i]] + b.eo[i]) % 2; }
  st.cp = ncp; st.co = nco; st.ep = nep; st.eo = neo;
}

// The cubie state a 54-letter facelet string names, or null when it names none.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j; co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// Replays moves on a copy of the state; true when the cube ends solved.
function verifySolution(st, moves) {
  const c = { cp: st.cp.slice(), co: st.co.slice(), ep: st.ep.slice(), eo: st.eo.slice() };
  for (const m of moves) for (let k = 0; k <= m % 3; k++) applyFaceFull(c, (m / 3) | 0);
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// --- coordinates ------------------------------------------------------------
// twist: corner orientations co[0..6] as a base-3 number (co[7] follows).
function twistGet(co) { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; }
function twistSet(co, v) { let s = 0; for (let i = 6; i >= 0; i--) { co[i] = v % 3; s += co[i]; v = (v / 3) | 0; } co[7] = (3 - (s % 3)) % 3; }
// flip: edge orientations eo[0..10] as a binary number.
function flipGet(eo) { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; }
function flipSet(eo, v) { let s = 0; for (let i = 10; i >= 0; i--) { eo[i] = v % 2; s += eo[i]; v = (v / 2) | 0; } eo[11] = (2 - (s % 2)) % 2; }
// The four E-slice edge positions as a combinadic (0..494), counted so the
// solved state (slice edges at positions 8..11) is 0: value = 494 - raw index.
function sliceGet(ep) { let idx = 0, x = 0; for (let i = 0; i < 12; i++) if (ep[i] >= 8) { idx += Cnk(i, x + 1); x++; } return 494 - idx; }
function slicePositions(v) {
  const pos = [0, 0, 0, 0];
  let rem = 494 - v;
  for (let k = 3; k >= 0; k--) { let n = k; while (Cnk(n + 1, k + 1) <= rem) n++; pos[k] = n; rem -= Cnk(n, k + 1); }
  return pos;
}
function sliceSet(ep, idx) {
  const pos = slicePositions(idx);
  let s = 0, o = 0;
  for (let i = 0; i < 12; i++) { if (s < 4 && pos[s] === i) { ep[i] = 8 + s; s++; } else { ep[i] = o; o++; } }
}
// Corner permutation as a Lehmer code (0..40319).
function cpGet(cp) { let idx = 0; for (let i = 0; i < 8; i++) { let c = 0; for (let j = i + 1; j < 8; j++) if (cp[j] < cp[i]) c++; idx = idx * (8 - i) + c; } return idx; }
function cpSet(cp, idx) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) { const f = FACT[7 - i]; const c = (idx / f) | 0; idx %= f; cp[i] = avail[c]; for (let j = c; j < 7; j++) avail[j] = avail[j + 1]; }
}
// Permutation of the eight U/D edges (UR..DB) as a Lehmer code (0..40319).
// Only meaningful at G1 states, where those edges sit in positions 0..7.
function ep8Get(ep) { let idx = 0; for (let i = 0; i < 8; i++) { let c = 0; for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) c++; idx = idx * (8 - i) + c; } return idx; }
function ep8Set(ep, idx) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) { const f = FACT[7 - i]; const c = (idx / f) | 0; idx %= f; ep[i] = avail[c]; for (let j = c; j < 7; j++) avail[j] = avail[j + 1]; }
  ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11;
}
// Permutation of the four E-slice edges within the slice as a Lehmer code
// (0..23). Only meaningful at G1 states, where they sit in positions 8..11.
function slice24Get(ep) { let idx = 0; for (let i = 0; i < 4; i++) { let c = 0; for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) c++; idx = idx * (4 - i) + c; } return idx; }
function slice24Set(ep, idx) {
  const avail = [8, 9, 10, 11];
  for (let i = 0; i < 4; i++) { const f = FACT[3 - i]; const c = (idx / f) | 0; idx %= f; ep[8 + i] = avail[c]; for (let j = c; j < 3; j++) avail[j] = avail[j + 1]; }
}

// --- tables -----------------------------------------------------------------
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495;
const N_CP = 40320, N_EP8 = 40320, N_SL24 = 24;
// The ten G1 moves, in face order: U U2 U' R2 F2 D D2 D' L2 B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const G1IDX = new Int8Array(18).fill(-1);
for (let g = 0; g < 10; g++) G1IDX[MOVES2[g]] = g;
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
const T = {};

// Builds a move table over all 18 moves: for every coordinate value, the value
// after each move. One set per value; each face is applied four times (back to
// the start), recording the coordinate after the first three applications.
function buildMoveTable18(size, setFn, getFn, arr, applyFn) {
  const table = new Int32Array(size * 18);
  for (let i = 0; i < size; i++) {
    setFn(arr, i);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) { applyFn(arr, f); table[i * 18 + f * 3 + p] = getFn(arr); }
      applyFn(arr, f);
    }
  }
  return table;
}
// Builds a move table over the ten G1 moves only, same trick; U and D record
// all three powers, R, F, L and B only the half turn. Entries land in MOVES2
// order, so index g means move MOVES2[g].
function buildMoveTableG1(size, setFn, getFn, arr, applyFn) {
  const table = new Int32Array(size * 10);
  for (let i = 0; i < size; i++) {
    setFn(arr, i);
    let g = 0;
    for (let f = 0; f < 6; f++) {
      const all = (f === 0 || f === 3);
      for (let p = 0; p < 3; p++) {
        applyFn(arr, f);
        if (all || p === 1) table[i * 10 + g++] = getFn(arr);
      }
      applyFn(arr, f);
    }
  }
  return table;
}
// Breadth-first pruning table over the combined (twist, slice) coordinate.
function buildSliceTwistPrun() {
  const N = N_TWIST * N_SLICE;
  const t = new Int8Array(N).fill(-1);
  t[0] = 0;
  const q = new Int32Array(N);
  let head = 0, tail = 1;
  const tw = T.twistMove, sl = T.sliceMove;
  while (head < tail) {
    const i = q[head++];
    const d = t[i] + 1;
    const a = (i / N_SLICE) | 0, b = i % N_SLICE;
    const ba = a * 18, bb = b * 18;
    for (let m = 0; m < 18; m++) {
      const j = tw[ba + m] * N_SLICE + sl[bb + m];
      if (t[j] < 0) { t[j] = d; q[tail++] = j; }
    }
  }
  return t;
}
// Breadth-first pruning table over the combined (flip, slice) coordinate.
function buildSliceFlipPrun() {
  const N = N_FLIP * N_SLICE;
  const t = new Int8Array(N).fill(-1);
  t[0] = 0;
  const q = new Int32Array(N);
  let head = 0, tail = 1;
  const fl = T.flipMove, sl = T.sliceMove;
  while (head < tail) {
    const i = q[head++];
    const d = t[i] + 1;
    const a = (i / N_SLICE) | 0, b = i % N_SLICE;
    const ba = a * 18, bb = b * 18;
    for (let m = 0; m < 18; m++) {
      const j = fl[ba + m] * N_SLICE + sl[bb + m];
      if (t[j] < 0) { t[j] = d; q[tail++] = j; }
    }
  }
  return t;
}
// Breadth-first pruning table over the combined (E-slice perm, U/D edge perm)
// coordinate, G1 moves only.
function buildSliceEdgePrun() {
  const N = N_SL24 * N_EP8;
  const t = new Int8Array(N).fill(-1);
  t[0] = 0;
  const q = new Int32Array(N);
  let head = 0, tail = 1;
  const sl = T.slMove, ep = T.epMove;
  while (head < tail) {
    const i = q[head++];
    const d = t[i] + 1;
    const a = (i / N_EP8) | 0, b = i % N_EP8;
    const ba = a * 10, bb = b * 10;
    for (let g = 0; g < 10; g++) {
      const j = sl[ba + g] * N_EP8 + ep[bb + g];
      if (t[j] < 0) { t[j] = d; q[tail++] = j; }
    }
  }
  return t;
}
// Breadth-first pruning table over the combined (corner perm, E-slice perm)
// coordinate, G1 moves only.
function buildCpSlicePrun() {
  const N = N_CP * N_SL24;
  const t = new Int8Array(N).fill(-1);
  t[0] = 0;
  const q = new Int32Array(N);
  let head = 0, tail = 1;
  const cp = T.cpMove, sl = T.slMove;
  while (head < tail) {
    const i = q[head++];
    const d = t[i] + 1;
    const a = (i / N_SL24) | 0, b = i % N_SL24;
    const ba = a * 10, bb = b * 10;
    for (let g = 0; g < 10; g++) {
      const j = cp[ba + g] * N_SL24 + sl[bb + g];
      if (t[j] < 0) { t[j] = d; q[tail++] = j; }
    }
  }
  return t;
}

function initTables() {
  if (T.ready) return;
  const co = new Array(8).fill(0), eo = new Array(12).fill(0);
  const cp = [0, 1, 2, 3, 4, 5, 6, 7], ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  T.twistMove = buildMoveTable18(N_TWIST, twistSet, twistGet, co, applyCo);
  T.flipMove = buildMoveTable18(N_FLIP, flipSet, flipGet, eo, applyEo);
  T.sliceMove = buildMoveTable18(N_SLICE, sliceSet, sliceGet, ep.slice(), applyEp);
  T.cpMove = buildMoveTableG1(N_CP, cpSet, cpGet, cp.slice(), applyCp);
  T.epMove = buildMoveTableG1(N_EP8, ep8Set, ep8Get, ep.slice(), applyEp);
  T.slMove = buildMoveTableG1(N_SL24, slice24Set, slice24Get, ep.slice(), applyEp);
  T.sliceTwist = buildSliceTwistPrun();
  T.sliceFlip = buildSliceFlipPrun();
  T.sliceEdge = buildSliceEdgePrun();
  T.cpSlice = buildCpSlicePrun();
  T.ready = true;
}

// --- search -----------------------------------------------------------------
// Moves allowed after a move of face `last` (6 = no previous move): never the
// same face twice running, and opposite faces only in the order U D, R L, F B.
const NEXT1 = [], NEXT2 = [];
for (let last = 0; last < 7; last++) {
  const a1 = [], a2 = [];
  for (let face = 0; face < 6; face++) {
    if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) a1.push(face * 3 + p);
  }
  for (const m of MOVES2) { const face = (m / 3) | 0; if (last === 6 || (face !== last && face !== last - 3)) a2.push(m); }
  NEXT1.push(a1);
  NEXT2.push(a2);
}

// Searches for the shortest solution of one cube within the node budget.
// maxLen: longest solution accepted. firstOnly: stop at the first solution.
// stopAt: stop improving once bestLen <= stopAt (0 never stops early).
// Returns { moves, nodes }; moves is null when nothing fits maxLen.
function searchCube(st, maxLen, nodeBudget, firstOnly, stopAt) {
  initTables();
  const twist0 = twistGet(st.co), flip0 = flipGet(st.eo), slice0 = sliceGet(st.ep);
  const path = new Int8Array(32);
  let best = null, bestLen = maxLen + 1, spent = 0, stop = false;
  const sliceTwist = T.sliceTwist, sliceFlip = T.sliceFlip, sliceEdge = T.sliceEdge, cpSlice = T.cpSlice;
  const twistMove = T.twistMove, flipMove = T.flipMove, sliceMove = T.sliceMove;
  const cpMove = T.cpMove, epMove = T.epMove, slMove = T.slMove;
  function phase2(depth, togo, cp, ep, sl, last) {
    if (++spent > nodeBudget) { stop = true; return false; }
    if (togo === 0) return cp === 0 && ep === 0 && sl === 0;
    const a = sliceEdge[sl * N_EP8 + ep], b = cpSlice[cp * N_SL24 + sl];
    if ((a > b ? a : b) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k], g = G1IDX[m];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, cpMove[cp * 10 + g], epMove[ep * 10 + g], slMove[sl * 10 + g], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }
  function startPhase2(d1) {
    // Replay the phase-1 path on the cubie state to read the phase-2 coords.
    const cp = st.cp.slice(), ep = st.ep.slice();
    for (let i = 0; i < d1; i++) {
      const m = path[i], f = (m / 3) | 0;
      for (let k = 0; k <= m % 3; k++) { applyCp(cp, f); applyEp(ep, f); }
    }
    const cpC = cpGet(cp), epC = ep8Get(ep), slC = slice24Get(ep);
    const last = d1 === 0 ? 6 : ((path[d1 - 1] / 3) | 0);
    const a = sliceEdge[slC * N_EP8 + epC], b = cpSlice[cpC * N_SL24 + slC];
    const d2min = a > b ? a : b;
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, cpC, epC, slC, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (firstOnly || bestLen <= stopAt) stop = true;
        return;
      }
      if (stop) return;
    }
  }
  function phase1(depth, togo, twist, flip, slice, last) {
    if (++spent > nodeBudget) { stop = true; return; }
    if (togo === 0) {
      // In G1 only when the last move was not itself a phase-2 move: such a
      // state was already reached one move earlier, with more phase-2 budget.
      if (twist === 0 && flip === 0 && slice === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    const a = sliceTwist[twist * N_SLICE + slice], b = sliceFlip[flip * N_SLICE + slice];
    if ((a > b ? a : b) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], (m / 3) | 0);
      if (stop) return;
    }
  }
  // Phase 1 never needs more than 12 moves; cap the depth there.
  const d1max = maxLen < 12 ? maxLen : 12;
  for (let d1 = 0; d1 <= d1max && d1 < bestLen && !stop; d1++) phase1(0, d1, twist0, flip0, slice0, 6);
  return { moves: best, nodes: Math.min(spent, nodeBudget) };
}

// Node budgets, hard-capped per cube so the whole set stays well inside the
// 60-second wall on one CPU. One search does both jobs: it finds the first
// solution of at most 20 moves, then keeps hunting for 19 within the same
// budget (re-running the search for 19 would re-explore every phase-1 level).
// STOP_AT is 19, not 18: cubes stuck at 19 almost never reach 18 even with
// far more nodes, while cubes at 20-22 do improve with more nodes, so the
// budget goes to them instead.
const NODES_MAIN = 24000000;
const NODES_FALLBACK = 3000000;
const STOP_AT = 19;

// Solves one cube: a solution of at most 21 moves first (improving to 19
// while the budget lasts), with longer caps as defensive fallbacks. The 21
// cap matters: a cube with no solution of 20 still gets its 21 in this same
// pass instead of falling back to a first-found 22.
function solveOne(st) {
  let r = searchCube(st, 21, NODES_MAIN, false, STOP_AT);
  let best = r.moves;
  if (!best) { // defensive fallback: longer caps, much smaller budgets
    r = searchCube(st, 22, NODES_FALLBACK, true, 0);
    best = r.moves;
  }
  if (!best) {
    r = searchCube(st, 24, 6000000, true, 0);
    best = r.moves;
  }
  return best;
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  initTables();
  for (const id of readdirSync(I).sort()) {
    let moves = null;
    try {
      const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
      const st = fromFacelets(text);
      if (!st) throw new Error('cube.txt names no cube');
      moves = solveOne(st);
      if (moves && !verifySolution(st, moves)) console.error(id + ': internal verify FAILED');
      if (!moves) console.error(id + ': no solution found');
    } catch (e) {
      console.error(id + ': ' + (e && e.message ? e.message : String(e)));
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
  }
}

// Run main() only when executed directly (node main.ts); importing this file
// for tests does not solve anything.
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main();

export { initTables, fromFacelets, verifySolution, searchCube, solveOne, moveName, T, twistGet, twistSet, flipGet, flipSet, sliceGet, sliceSet, cpGet, cpSet, ep8Get, ep8Set, slice24Get, slice24Set };
