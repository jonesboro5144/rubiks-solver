// rubiks-solver — a from-scratch two-phase Rubik's Cube solver (Kociemba's algorithm,
// implemented independently: own coordinate code, own pruning tables built at runtime,
// own search). Plain JavaScript in a .ts file, so it runs under Node 22 type stripping.
// Solves each 3x3x3 scramble on all three axes and keeps the shortest solution.
// Deterministic: the search budgets work by counted nodes, never by the clock.

// ---------- cube facts (Kociemba order) ----------
// Corners URF UFL ULB UBR DFR DLF DBL DRB ; edges UR UF UL UB DR DF DL DB FR FL BL BR
const FACES = 'URFDLB';
// The six quarter turns as cubie permutations + orientation deltas.
// newCp[to] = cp[B.cp[to]] ; newCo[to] = (co[B.cp[to]] + B.co[to]) % 3 (same for edges, % 2).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
// Facelet positions (0-based, faces U R F D L B, 9 each) of each corner / edge.
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
// binomials
const BIN = [];
for (let n = 0; n <= 12; n++) { BIN[n] = []; for (let k = 0; k <= 12; k++) BIN[n][k] = (k === 0 || k === n) ? 1 : (k > n ? 0 : BIN[n - 1][k - 1] + BIN[n - 1][k]); } // note: BIN[0][0]=1 handled; fix row 0
BIN[0] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

// ---------- coordinate encode / decode ----------
function twistOf(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + eo[i]; return f; }
function sliceOf(ep) {
  // Combination index of the positions of the 8 UD edges (values 0..7) among the 12:
  // solved -> positions 0..7 -> index 0. (The complement positions hold the slice edges.)
  let idx = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] < 8) { idx += BIN[i][k + 1]; k++; }
  return idx;
}
function permRank(a) {
  let r = 0; const n = a.length;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++; r += c * FACT[n - 1 - i]; }
  return r;
}
function permUnrank(r, n, out) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (r / f) | 0; r -= q * f; out[i] = avail.splice(q, 1)[0]; }
  return out;
}
function sliceUnrank(idx, out) {
  // out: the 8 positions (increasing) of the UD edges for this slice index.
  let rem = idx;
  for (let k = 7; k >= 0; k--) { let n = k; while (BIN[n + 1][k + 1] <= rem) n++; out[k] = n; rem -= BIN[n][k + 1]; }
  return out;
}

// ---------- cube object (only for parsing + replaying phase-1 paths) ----------
function newCube() { return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }; }
const _cp = new Array(8), _co = new Array(8), _ep = new Array(12), _eo = new Array(12);
function applyFace(c, f) {
  const B = BASIC[f];
  for (let i = 0; i < 8; i++) { _cp[i] = c.cp[B.cp[i]]; _co[i] = (c.co[B.cp[i]] + B.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { _ep[i] = c.ep[B.ep[i]]; _eo[i] = (c.eo[B.ep[i]] + B.eo[i]) % 2; }
  for (let i = 0; i < 8; i++) { c.cp[i] = _cp[i]; c.co[i] = _co[i]; }
  for (let i = 0; i < 12; i++) { c.ep[i] = _ep[i]; c.eo[i] = _eo[i]; }
}
function applyMove(c, m) { const f = (m / 3) | 0, p = m % 3; for (let k = 0; k <= p; k++) applyFace(c, f); }
function applyMoves(c, moves) { for (const m of moves) applyMove(c, m); }

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = newCube();
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// ---------- move tables (built at runtime from the definitions above) ----------
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495;
const N_CP = 40320, N_UD = 40320, N_E = 24, N_EP = N_UD * N_E;
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const INV = [2, 1, 0]; // inverse power

let twistM, flipM, sliceM, cpM, udM, eM;
let twistP, flipP, sliceP, cornerP, edgeP;
let sliceTwistP, sliceFlipP; // combined phase-1 pruning tables (much stronger heuristic)

function buildTables() {
  // twist move table: newCo[to] = (co[B.cp[to]] + B.co[to]) % 3
  twistM = new Int32Array(N_TWIST * 18);
  {
    const co = new Array(8), tmp = new Array(8);
    for (let t = 0; t < N_TWIST; t++) {
      let x = t, s = 0;
      for (let i = 0; i < 7; i++) { co[i] = x % 3; s += co[i]; x = (x / 3) | 0; }
      co[7] = (3 - (s % 3)) % 3;
      for (let m = 0; m < 18; m++) {
        const B = BASIC[(m / 3) | 0], p = m % 3;
        let cur = co.slice();
        for (let k = 0; k <= p; k++) {
          for (let i = 0; i < 8; i++) tmp[i] = (cur[B.cp[i]] + B.co[i]) % 3;
          for (let i = 0; i < 8; i++) cur[i] = tmp[i];
        }
        twistM[t * 18 + m] = twistOf(cur);
      }
    }
  }
  // flip move table
  flipM = new Int32Array(N_FLIP * 18);
  {
    const eo = new Array(12), tmp = new Array(12);
    for (let f = 0; f < N_FLIP; f++) {
      let x = f, s = 0;
      for (let i = 0; i < 11; i++) { eo[i] = x % 2; s += eo[i]; x = (x / 2) | 0; }
      eo[11] = s % 2;
      for (let m = 0; m < 18; m++) {
        const B = BASIC[(m / 3) | 0], p = m % 3;
        let cur = eo.slice();
        for (let k = 0; k <= p; k++) {
          for (let i = 0; i < 12; i++) tmp[i] = (cur[B.ep[i]] + B.eo[i]) % 2;
          for (let i = 0; i < 12; i++) cur[i] = tmp[i];
        }
        flipM[f * 18 + m] = flipOf(cur);
      }
    }
  }
  // slice move table: track positions of slice edges (values >= 8)
  sliceM = new Int32Array(N_SLICE * 18);
  {
    const ep = new Array(12), pos = new Array(8), tmp = new Array(12);
    for (let s = 0; s < N_SLICE; s++) {
      sliceUnrank(s, pos);
      const rest = [8, 9, 10, 11];
      for (let i = 0; i < 12; i++) ep[i] = -1;
      for (let k = 0; k < 8; k++) ep[pos[k]] = k;
      let r = 0;
      for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = rest[r++];
      const rep = ep.slice();
      for (let m = 0; m < 18; m++) {
        const B = BASIC[(m / 3) | 0], p = m % 3;
        let cur = rep.slice();
        for (let k = 0; k <= p; k++) {
          for (let i = 0; i < 12; i++) tmp[i] = cur[B.ep[i]];
          for (let i = 0; i < 12; i++) cur[i] = tmp[i];
        }
        sliceM[s * 18 + m] = sliceOf(cur);
      }
    }
  }
  // phase-2 corner permutation move table (10 moves)
  cpM = new Int32Array(N_CP * 10);
  {
    const cp = new Array(8), nc = new Array(8);
    for (let c = 0; c < N_CP; c++) {
      permUnrank(c, 8, cp);
      const rep = cp.slice();
      for (let mi = 0; mi < 10; mi++) {
        const m = P2_MOVES[mi], B = BASIC[(m / 3) | 0], p = m % 3;
        let cur = rep.slice();
        for (let k = 0; k <= p; k++) {
          for (let i = 0; i < 8; i++) nc[i] = cur[B.cp[i]];
          for (let i = 0; i < 8; i++) cur[i] = nc[i];
        }
        cpM[c * 10 + mi] = permRank(cur);
      }
    }
  }
  // phase-2 UD-edge permutation move table.
  // A phase-2 move (a whole half/quarter turn) keeps UD edges in UD positions, but its
  // intermediate quarter turns do not, so apply it to a full 12-edge array, then read off.
  udM = new Int32Array(N_UD * 10);
  {
    const ep = new Array(12), tmp = new Array(12), ud = new Array(8);
    for (let u = 0; u < N_UD; u++) {
      permUnrank(u, 8, ud);
      for (let mi = 0; mi < 10; mi++) {
        const m = P2_MOVES[mi], B = BASIC[(m / 3) | 0], p = m % 3;
        for (let i = 0; i < 8; i++) ep[i] = ud[i];
        for (let i = 8; i < 12; i++) ep[i] = i;
        for (let k = 0; k <= p; k++) {
          for (let i = 0; i < 12; i++) tmp[i] = ep[B.ep[i]];
          for (let i = 0; i < 12; i++) ep[i] = tmp[i];
        }
        udM[u * 10 + mi] = permRank(ep.slice(0, 8));
      }
    }
  }
  // phase-2 E-edge permutation move table (same full-array application).
  eM = new Int32Array(N_E * 10);
  {
    const ep = new Array(12), tmp = new Array(12), e = new Array(4);
    for (let x = 0; x < N_E; x++) {
      permUnrank(x, 4, e);
      for (let mi = 0; mi < 10; mi++) {
        const m = P2_MOVES[mi], B = BASIC[(m / 3) | 0], p = m % 3;
        for (let i = 0; i < 8; i++) ep[i] = i;
        for (let i = 8; i < 12; i++) ep[i] = 8 + e[i - 8];
        for (let k = 0; k <= p; k++) {
          for (let i = 0; i < 12; i++) tmp[i] = ep[B.ep[i]];
          for (let i = 0; i < 12; i++) ep[i] = tmp[i];
        }
        eM[x * 10 + mi] = permRank(ep.slice(8).map((v) => v - 8));
      }
    }
  }
  // pruning tables by BFS
  twistP = bfsPrune(twistM, N_TWIST, 18);
  flipP = bfsPrune(flipM, N_FLIP, 18);
  sliceP = bfsPrune(sliceM, N_SLICE, 18);
  cornerP = bfsPrune(cpM, N_CP, 10);
  // combined edge pruning table: index ud*24+e, moves via udM/eM
  edgeP = new Uint8Array(N_EP).fill(255);
  edgeP[0] = 0;
  {
    const q = new Int32Array(N_EP);
    let head = 0, tail = 0, depth = 0;
    q[tail++] = 0;
    while (head < tail) {
      const end = tail; depth++;
      while (head < end) {
        const s = q[head++];
        const ud = (s / 24) | 0, e = s % 24;
        const ub = ud * 10, eb = e * 10;
        for (let mi = 0; mi < 10; mi++) {
          const ns = udM[ub + mi] * 24 + eM[eb + mi];
          if (edgeP[ns] === 255) { edgeP[ns] = depth; q[tail++] = ns; }
        }
      }
    }
  }
  // Combined phase-1 pruning tables: index slice*2187+twist and slice*2048+flip.
  // BFS over the product coordinate with the 18 moves (neighbours via the component tables).
  sliceTwistP = bfsCombined(sliceM, twistM, N_SLICE, N_TWIST);
  sliceFlipP = bfsCombined(sliceM, flipM, N_SLICE, N_FLIP);
}

function bfsCombined(moveA, moveB, sizeA, sizeB) {
  const size = sizeA * sizeB;
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  const q = new Int32Array(size);
  let head = 0, tail = 0, depth = 0;
  q[tail++] = 0;
  while (head < tail) {
    const end = tail; depth++;
    while (head < end) {
      const s = q[head++];
      const a = (s / sizeB) | 0, b = s % sizeB;
      const ab = a * 18, bb = b * 18;
      for (let m = 0; m < 18; m++) {
        const ns = moveA[ab + m] * sizeB + moveB[bb + m];
        if (table[ns] === 255) { table[ns] = depth; q[tail++] = ns; }
      }
    }
  }
  return table;
}

function bfsPrune(moveTable, size, nMoves) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  const q = new Int32Array(size);
  let head = 0, tail = 0, depth = 0;
  q[tail++] = 0;
  while (head < tail) {
    const end = tail; depth++;
    while (head < end) {
      const s = q[head++];
      const base = s * nMoves;
      for (let m = 0; m < nMoves; m++) {
        const ns = moveTable[base + m];
        if (table[ns] === 255) { table[ns] = depth; q[tail++] = ns; }
      }
    }
  }
  return table;
}

// ---------- whole-cube rotations (try all three two-phase axes) ----------
// perm[i] = old facelet index whose sticker moves to new index i.
// map[new face] = old face (a move on the new face is the same turn of the old face).
const ROTATIONS = [
  { perm: null, map: [0, 1, 2, 3, 4, 5] },
  { perm: [11, 14, 17, 10, 13, 16, 9, 12, 15, 29, 32, 35, 28, 31, 34, 27, 30, 33, 20, 23, 26, 19, 22, 25, 18, 21, 24, 38, 41, 44, 37, 40, 43, 36, 39, 42, 2, 5, 8, 1, 4, 7, 0, 3, 6, 51, 48, 45, 52, 49, 46, 53, 50, 47], map: [1, 3, 2, 4, 0, 5] }, // new U = old R
  { perm: [18, 19, 20, 21, 22, 23, 24, 25, 26, 15, 12, 9, 16, 13, 10, 17, 14, 11, 27, 28, 29, 30, 31, 32, 33, 34, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 38, 41, 44, 37, 40, 43, 36, 39, 42, 8, 7, 6, 5, 4, 3, 2, 1, 0], map: [2, 1, 3, 5, 4, 0] }, // new U = old F
];
function rotateFacelets(s, perm) {
  if (!perm) return s;
  let out = '';
  for (let i = 0; i < 54; i++) out += s[perm[i]];
  return out;
}

// After a rotation the centres carry other faces' colours; rename each sticker
// letter (old colour) to the new face it now sits on, so the string parses in
// the standard frame. map[newFace] = oldFace, so the substitution is its inverse.
function relabelForAxis(s, map) {
  const sub = new Array(6);
  for (let nf = 0; nf < 6; nf++) sub[map[nf]] = nf;
  let out = '';
  for (const ch of s) out += FACES[sub[FACES.indexOf(ch)]];
  return out;
}

// ---------- search ----------
// Tunables (deterministic: budgets counted in nodes, never the clock).
const D1MAX = 12;
const NODES_PER_CUBE = 3000000;
const CUBE_NODE_CAP = 4000000; // hard cap: total nodes for one cube, all axes and retries
const P2_ATTEMPT_CAP = 60000;
const FIRST_BUDGET = 200000;

let nodes = 0;          // nodes used for the current cube
let nodeLimit = 0;      // per-cube node budget
let p2Start = 0;        // nodes at the start of the current phase-2 attempt
let p2Capped = false;   // current phase-2 attempt exceeded its own cap
let best = 23;          // best total length found so far
let bestMoves = null;   // move numbers of the best solution
let aborted = false;    // node budget exhausted
let stopSearch = false; // stop at the first solution (first-solution pass)
let firstOnly = false;  // first-solution pass flag
let p2CapLimit = P2_ATTEMPT_CAP; // per phase-2 attempt node cap (raised in first-solution mode)
let lastNodes = 0;      // nodes used by the last solveCube call
const DBG = { g1attempts: 0, p2ok: 0, p2cap: 0, p2fail: 0, passNodes: [], attempts: [] };
const p1path = new Array(16);
const p2path = new Array(20);

// phase-2 IDA*: returns depth found (0..limit) or -1; fills p2path.
function dfs2(cp, ud, e, depth, limit, lastFace) {
  nodes++;
  if (nodes > nodeLimit) { aborted = true; return -1; }
  if (nodes - p2Start > p2CapLimit) { p2Capped = true; return -1; }
  if (depth === limit) return (cp === 0 && ud === 0 && e === 0) ? depth : -1;
  const h = cornerP[cp] > edgeP[ud * 24 + e] ? cornerP[cp] : edgeP[ud * 24 + e];
  if (depth + h > limit) return -1;
  const cb = cp * 10, ub = ud * 10, eb = e * 10;
  for (let mi = 0; mi < 10; mi++) {
    const m = P2_MOVES[mi], face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace === 0 && face === 3) continue; // D after U: same state as U after D
    if (lastFace === 1 && face === 4) continue; // L after R
    if (lastFace === 2 && face === 5) continue; // B after F
    p2path[depth] = m;
    const r = dfs2(cpM[cb + mi], udM[ub + mi], eM[eb + mi], depth + 1, limit, face);
    if (r >= 0) return r;
    if (aborted || stopSearch) return -1;
  }
  return -1;
}

function search2(cp, ud, e, limit) {
  const h0 = cornerP[cp] > edgeP[ud * 24 + e] ? cornerP[cp] : edgeP[ud * 24 + e];
  p2Start = nodes; p2Capped = false;
  for (let d = h0; d <= limit; d++) {
    const r = dfs2(cp, ud, e, 0, d, -1);
    if (r >= 0) return r;
    if (aborted || p2Capped) return -1;
  }
  return -1;
}

// phase-1 DFS with exact depth limit; at G1 nodes of exactly that depth, try phase 2.
function dfs1(t, f, s, depth, limit, lastFace, cube) {
  nodes++;
  if (nodes > nodeLimit) { aborted = true; return; }
  const h1 = sliceTwistP[s * 2187 + t] > sliceFlipP[s * 2048 + f] ? sliceTwistP[s * 2187 + t] : sliceFlipP[s * 2048 + f];
  if (depth + h1 > limit) return;
  if (t === 0 && f === 0 && s === 0 && depth === limit) {
    // G1 reached at exactly this depth: try phase 2 to strictly improve.
    const cp = permRank(cube.cp);
    const ud = permRank(cube.ep.slice(0, 8));
    const e = permRank(cube.ep.slice(8).map((v) => v - 8));
    const lb2 = Math.max(cornerP[cp], edgeP[ud * 24 + e]);
    if (depth + lb2 < best) {
      DBG.g1attempts++;
      const p2lim = firstOnly ? Math.min(best - 1 - depth, 13) : best - 1 - depth;
      const nb = nodes;
      const d2 = search2(cp, ud, e, p2lim);
      DBG.attempts.push([depth, lb2, p2lim, nodes - nb, d2, p2Capped]);
      if (d2 >= 0) {
        DBG.p2ok++;
        best = depth + d2;
        bestMoves = p1path.slice(0, depth).concat(p2path.slice(0, d2));
        if (firstOnly) { stopSearch = true; return; }
      } else if (p2Capped) DBG.p2cap++;
      else DBG.p2fail++;
      if (aborted || stopSearch) return;
    }
    return; // do not descend past a G1 node at the depth limit
  }
  if (depth === limit) return;
  const tb = t * 18, fb = f * 18, sb = s * 18;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace === 0 && face === 3) continue;
    if (lastFace === 1 && face === 4) continue;
    if (lastFace === 2 && face === 5) continue;
    p1path[depth] = m;
    applyMove(cube, m);
    dfs1(twistM[tb + m], flipM[fb + m], sliceM[sb + m], depth + 1, limit, face, cube);
    applyMove(cube, face * 3 + INV[m % 3]);
    if (aborted || stopSearch) return;
  }
}

function solveCube(cube, budget, bestInit, first) {
  const startNodes = nodes;
  nodeLimit = Math.min(startNodes + budget, CUBE_NODE_CAP);
  best = bestInit; bestMoves = null; aborted = false;
  stopSearch = false; firstOnly = !!first;
  p2CapLimit = firstOnly ? 500000 : P2_ATTEMPT_CAP;
  const t0 = twistOf(cube.co), f0 = flipOf(cube.eo), s0 = sliceOf(cube.ep);
  const lb1 = Math.max(sliceTwistP[s0 * 2187 + t0], sliceFlipP[s0 * 2048 + f0]);
  const work = newCube();
  work.cp = cube.cp.slice(); work.co = cube.co.slice(); work.ep = cube.ep.slice(); work.eo = cube.eo.slice();
  // Passes of increasing phase-1 depth: shallow G1 states first (shorter totals).
  for (let d1 = lb1; d1 <= D1MAX && !aborted && !stopSearch; d1++) {
    const pn = nodes;
    dfs1(t0, f0, s0, 0, d1, -1, work);
    DBG.passNodes.push([d1, nodes - pn, best]);
    // a solution of length best is in hand; deeper passes can only improve it
    if (best <= d1 + 1) break; // cannot beat best with deeper phase 1 (phase 2 needs >= 0)
  }
  if (bestMoves === null && !firstOnly && bestInit >= 23) {
    // Last resort: generous limits (should not happen for 16-18 move scrambles).
    aborted = false; stopSearch = false; nodeLimit = CUBE_NODE_CAP; best = 23;
    for (let d1 = lb1; d1 <= 12 && !aborted; d1++) {
      dfs1(t0, f0, s0, 0, d1, -1, work);
      if (bestMoves !== null) break;
    }
  }
  lastNodes = nodes - startNodes;
  return bestMoves;
}

// Solve on all three axes (whole-cube rotations) and keep the shortest.
// Phase A: a fast first solution per axis; Phase B: improve each axis with a
// share of the remaining budget, always trying to beat the best found so far.
function solveAllAxes(facelets) {
  nodes = 0; // fresh node count for this cube; the hard cap bounds the whole cube
  let bestOverall = null, bestLen = 23, used = 0;
  const axes = [];
  for (let ax = 0; ax < 3; ax++) {
    const cube = fromFacelets(relabelForAxis(rotateFacelets(facelets, ROTATIONS[ax].perm), ROTATIONS[ax].map));
    if (!cube) continue; // a rotation that does not parse is skipped, never fatal
    axes.push({ ax, cube });
    const moves = solveCube(cube, FIRST_BUDGET, 23, true);
    used += lastNodes;
    if (moves) {
      const back = moves.map((m) => ROTATIONS[ax].map[(m / 3) | 0] * 3 + (m % 3));
      if (back.length < bestLen) { bestLen = back.length; bestOverall = back; }
    }
  }
  const remaining = Math.max(0, NODES_PER_CUBE - used);
  const share = Math.floor(remaining / 3);
  if (share > 0) {
    for (const { ax, cube } of axes) {
      const moves = solveCube(cube, share, bestLen, false);
      used += lastNodes;
      if (moves) {
        const back = moves.map((m) => ROTATIONS[ax].map[(m / 3) | 0] * 3 + (m % 3));
        if (back.length < bestLen) { bestLen = back.length; bestOverall = back; }
      }
    }
  }
  if (bestOverall === null && axes.length > 0) {
    // Extremely defensive: last resort on the unrotated cube, within the hard cap.
    const moves = solveCube(axes[0].cube, CUBE_NODE_CAP - used, 23, false);
    used += lastNodes;
    if (moves) bestOverall = moves;
  }
  return { moves: bestOverall, nodes: used };
}

function moveName(m) { return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]; }

// ---------- driver ----------
// Reads each instance under MAKEFUN_INPUT_DIR (default /input) and writes its
// solution to MAKEFUN_OUTPUT_DIR/<id>/solution.txt (default /output).
// Deterministic: the search budgets work by counted nodes, never by the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';

function main() {
  buildTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  for (const id of ids) {
    const facelets = readFileSync(`${I}/${id}/cube.txt`, 'utf8').trim();
    const { moves, nodes: used } = solveAllAxes(facelets);
    if (!moves) throw new Error(`${id}: no solution`);
    console.error(`${id}: ${moves.length} moves, ${used} nodes`);
    mkdirSync(`${O}/${id}`, { recursive: true });
    writeFileSync(`${O}/${id}/solution.txt`, moves.map(moveName).join(' ') + '\n');
  }
}

main();
