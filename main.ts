// Rubik's Cube solver for make.fun's rubiks-cube-solver-01 bounty.
//
// Approach: Kociemba's two-phase method, implemented from scratch. The cubie
// move tables are derived geometrically at startup: cubies sit on integer 3D
// coordinates, a face turn rotates one layer, and corner/edge orientation is
// read off the rotated sticker normals. Coordinate move tables and pruning
// tables are then built by breadth-first search over those moves. The search
// itself is budgeted by node counts only (never the clock), so two runs on
// the same set write identical bytes. Each cube is tried in several whole
// cube orientations (three phase axes, each also inverted) and the shortest
// verified solution wins.
//
// Input:  /input/<id>/cube.txt   (54 facelets, faces U R F D L B)
// Output: /output/<id>/solution.txt (moves like "R U2 F'")

import { chmodSync, existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ geometry

const LETTERS = 'URFDLB';
const FACE_DIR = [
  [0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1],
];
const CORNER_POS = [
  [1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1],
  [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1],
];
const EDGE_POS = [
  [1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1],
  [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1],
  [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1],
];
const vkey = (v) => v[0] + ',' + v[1] + ',' + v[2];
const dirLetter = (v) => LETTERS[FACE_DIR.findIndex((d) => vkey(d) === vkey(v))];

// Corner orientation: index of the U/D sticker's normal in the position's
// clockwise normal order (seen from outside the corner), Y first.
function cornerOrder(pos) {
  const [x, y, z] = pos;
  const X = [x, 0, 0], Y = [0, y, 0], Z = [0, 0, z];
  return x * y * z > 0 ? [Y, X, Z] : [Y, Z, X];
}
// Edge orientation: 0 when the cubie's primary sticker faces the position's
// primary face (U/D for UD-layer positions, F/B for slice positions).
function edgePrimary(pos) {
  return pos[1] !== 0 ? [0, pos[1], 0] : [0, 0, pos[2]];
}

// Facelet geometry: position + outward normal for each of the 54 facelets.
function faceletPosNormal(f, r, c) {
  if (f === 0) return [[c - 1, 1, r - 1], FACE_DIR[0]];
  if (f === 1) return [[1, 1 - r, 1 - c], FACE_DIR[1]];
  if (f === 2) return [[c - 1, 1 - r, 1], FACE_DIR[2]];
  if (f === 3) return [[c - 1, -1, 1 - r], FACE_DIR[3]];
  if (f === 4) return [[-1, 1 - r, c - 1], FACE_DIR[4]];
  return [[1 - c, 1 - r, -1], FACE_DIR[5]];
}
const FACELETS = [];
const FACELET_INDEX = new Map();
for (let f = 0; f < 6; f++) {
  for (let r = 0; r < 3; r++) {
    for (let c = 0; c < 3; c++) {
      const [pos, normal] = faceletPosNormal(f, r, c);
      FACELET_INDEX.set(vkey(pos) + '|' + vkey(normal), FACELETS.length);
      FACELETS.push({ pos, normal });
    }
  }
}
const cornerFacelets = CORNER_POS.map((pos) =>
  FACELETS.filter((fl) => vkey(fl.pos) === vkey(pos)));
const edgeFacelets = EDGE_POS.map((pos) =>
  FACELETS.filter((fl) => vkey(fl.pos) === vkey(pos)));
const cornerOrders = CORNER_POS.map(cornerOrder);
const edgePrimaries = EDGE_POS.map(edgePrimary);

function homeColors(pos) {
  const cols = [];
  for (let a = 0; a < 3; a++) {
    if (pos[a] === 0) continue;
    const d = [0, 0, 0];
    d[a] = pos[a];
    cols.push(dirLetter(d));
  }
  return cols.sort().join('');
}
const cornerHome = CORNER_POS.map(homeColors);
const edgeHome = EDGE_POS.map(homeColors);
const edgePrimaryColor = EDGE_POS.map((pos) => dirLetter(edgePrimary(pos)));

// Parse a 54-letter facelet string into cubie state {cp, co, ep, eo}.
function parseCube(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const fls = cornerFacelets[i];
    const cols = fls.map((fl) => s[FACELET_INDEX.get(vkey(fl.pos) + '|' + vkey(fl.normal))]);
    const udAt = cols.findIndex((ch) => ch === 'U' || ch === 'D');
    co[i] = cornerOrders[i].findIndex((n) => vkey(n) === vkey(fls[udAt].normal));
    cp[i] = cornerHome.indexOf([...cols].sort().join(''));
  }
  for (let i = 0; i < 12; i++) {
    const fls = edgeFacelets[i];
    const cols = fls.map((fl) => s[FACELET_INDEX.get(vkey(fl.pos) + '|' + vkey(fl.normal))]);
    const id = edgeHome.indexOf([...cols].sort().join(''));
    ep[i] = id;
    const primAt = cols.indexOf(edgePrimaryColor[id]);
    eo[i] = vkey(fls[primAt].normal) === vkey(edgePrimaries[i]) ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

// ------------------------------------------------------------- move derivation

// Rotate a vector by q right-hand quarter turns around coordinate axis a.
function rotAxis(v, a, q) {
  let [x, y, z] = v;
  for (let k = 0; k < ((q % 4) + 4) % 4; k++) {
    if (a === 0) { const t = y; y = -z; z = t; }
    else if (a === 1) { const t = z; z = -x; x = t; }
    else { const t = x; x = -y; y = t; }
  }
  return [x, y, z];
}
// Apply an orientation (images of the x, y, z axes) to a local vector.
function applyOri(ori, v) {
  return [
    ori[0][0] * v[0] + ori[1][0] * v[1] + ori[2][0] * v[2],
    ori[0][1] * v[0] + ori[1][1] * v[1] + ori[2][1] * v[2],
    ori[0][2] * v[0] + ori[1][2] * v[1] + ori[2][2] * v[2],
  ];
}
// Cubie move tables for the 18 moves (face*3 + power), derived by rotating
// the solved cube's layers and reading the resulting cubie state.
const MOVE_CP = [], MOVE_CO = [], MOVE_EP = [], MOVE_EO = [];
for (let face = 0; face < 6; face++) {
  const dir = FACE_DIR[face];
  const axis = dir.findIndex((v) => v !== 0);
  const sign = dir[axis];
  for (let power = 0; power < 3; power++) {
    const q = -sign * (power + 1); // clockwise seen from outside the face
    const turn = (v) => rotAxis(v, axis, q);
    const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
    for (let j = 0; j < 8; j++) {
      let pos = CORNER_POS[j];
      let ori = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
      if (pos[axis] === sign) { pos = turn(pos); ori = ori.map(turn); }
      const i = CORNER_POS.findIndex((p) => vkey(p) === vkey(pos));
      cp[i] = j;
      const udNormal = applyOri(ori, [0, CORNER_POS[j][1], 0]);
      co[i] = cornerOrders[i].findIndex((n) => vkey(n) === vkey(udNormal));
    }
    for (let j = 0; j < 12; j++) {
      let pos = EDGE_POS[j];
      let ori = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
      if (pos[axis] === sign) { pos = turn(pos); ori = ori.map(turn); }
      const i = EDGE_POS.findIndex((p) => vkey(p) === vkey(pos));
      ep[i] = j;
      const primNormal = applyOri(ori, edgePrimary(EDGE_POS[j]));
      eo[i] = vkey(primNormal) === vkey(edgePrimaries[i]) ? 0 : 1;
    }
    MOVE_CP.push(cp); MOVE_CO.push(co); MOVE_EP.push(ep); MOVE_EO.push(eo);
  }
}
// Apply move m to a cubie state in place (arrays cp, co, ep, eo).
function applyMove(st, m) {
  const mcp = MOVE_CP[m], mco = MOVE_CO[m], mep = MOVE_EP[m], meo = MOVE_EO[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = st.cp[mcp[i]]; co[i] = (st.co[mcp[i]] + mco[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = st.ep[mep[i]]; eo[i] = (st.eo[mep[i]] + meo[i]) % 2; }
  st.cp = cp; st.co = co; st.ep = ep; st.eo = eo;
}
function cloneState(st) {
  return { cp: st.cp.slice(), co: st.co.slice(), ep: st.ep.slice(), eo: st.eo.slice() };
}
function isSolved(st) {
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}
function inverseState(st) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let j = 0; j < 8; j++) { cp[st.cp[j]] = j; co[st.cp[j]] = (3 - st.co[j]) % 3; }
  for (let j = 0; j < 12; j++) { ep[st.ep[j]] = j; eo[st.ep[j]] = st.eo[j]; }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------- coordinates

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function permRank(p) {
  let rank = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++;
    rank += smaller * FACT[n - 1 - i];
  }
  return rank;
}
function permUnrank(rank, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const k = Math.floor(rank / f);
    rank -= k * f;
    out[i] = avail.splice(k, 1)[0];
  }
  return out;
}
const CNK = [];
for (let n = 0; n < 13; n++) {
  CNK.push(new Array(13).fill(0));
  CNK[n][0] = 1;
  for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + (CNK[n - 1][k] || 0);
}
function sliceRank(ep) {
  let rank = 0, seen = 0;
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) { seen++; rank += CNK[i][seen]; }
  }
  return rank;
}
function sliceUnrank(rank) {
  const pos = [];
  let rest = rank;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CNK[p + 1][k] <= rest) p++;
    pos.unshift(p);
    rest -= CNK[p][k];
  }
  const ep = new Array(12);
  let nextSlice = 8, nextUd = 0;
  for (let i = 0; i < 12; i++) ep[i] = pos.includes(i) ? nextSlice++ : nextUd++;
  return ep;
}
const twistOf = (co) => { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; };
const flipOf = (eo) => { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; };

// Coordinate move tables, built by applying cubie moves to representative
// states for every coordinate value.
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_PERM8 = 40320, N_PERM4 = 24;
const SLICE_GOAL = sliceRank([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
const P2_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];

const twistMove = new Uint16Array(N_TWIST * 18);
const flipMove = new Uint16Array(N_FLIP * 18);
const sliceMove = new Uint16Array(N_SLICE * 18);
for (let t = 0; t < N_TWIST; t++) {
  const co = new Array(8);
  let rest = t, sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = rest % 3; sum += co[i]; rest = (rest / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  for (let m = 0; m < 18; m++) {
    let v = 0;
    for (let i = 0; i < 7; i++) v = v * 3 + ((co[MOVE_CP[m][i]] + MOVE_CO[m][i]) % 3);
    twistMove[t * 18 + m] = v;
  }
}
for (let f = 0; f < N_FLIP; f++) {
  const eo = new Array(12);
  let rest = f, sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = rest % 2; sum += eo[i]; rest = (rest / 2) | 0; }
  eo[11] = sum % 2;
  for (let m = 0; m < 18; m++) {
    let v = 0;
    for (let i = 0; i < 11; i++) v = v * 2 + ((eo[MOVE_EP[m][i]] + MOVE_EO[m][i]) % 2);
    flipMove[f * 18 + m] = v;
  }
}
for (let sIdx = 0; sIdx < N_SLICE; sIdx++) {
  const ep = sliceUnrank(sIdx);
  for (let m = 0; m < 18; m++) {
    const nep = new Array(12);
    for (let i = 0; i < 12; i++) nep[i] = ep[MOVE_EP[m][i]];
    sliceMove[sIdx * 18 + m] = sliceRank(nep);
  }
}
const cornerMove2 = new Uint16Array(N_PERM8 * 10);
const edgeMove2 = new Uint16Array(N_PERM8 * 10);
const slicePermMove2 = new Uint16Array(N_PERM4 * 10);
for (let p = 0; p < N_PERM8; p++) {
  const perm = permUnrank(p, 8);
  for (let k = 0; k < 10; k++) {
    const m = P2_MOVES[k];
    const nc = new Array(8), ne = new Array(8);
    for (let i = 0; i < 8; i++) { nc[i] = perm[MOVE_CP[m][i]]; ne[i] = perm[MOVE_EP[m][i]]; }
    cornerMove2[p * 10 + k] = permRank(nc);
    edgeMove2[p * 10 + k] = permRank(ne);
  }
}
for (let p = 0; p < N_PERM4; p++) {
  const perm = permUnrank(p, 4).map((v) => v + 8);
  for (let k = 0; k < 10; k++) {
    const m = P2_MOVES[k];
    const ns = new Array(4);
    for (let i = 0; i < 4; i++) ns[i] = perm[MOVE_EP[m][8 + i] - 8] - 8;
    slicePermMove2[p * 10 + k] = permRank(ns);
  }
}
// Corner permutation under all 18 moves, so phase1 can carry the corner
// coordinate directly instead of a corner array.
const cornerMove1 = new Uint16Array(N_PERM8 * 18);
const permParity8 = new Uint8Array(N_PERM8);
for (let p = 0; p < N_PERM8; p++) {
  const perm = permUnrank(p, 8);
  let inv = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (perm[j] < perm[i]) inv++;
  permParity8[p] = inv % 2;
  for (let m = 0; m < 18; m++) {
    const nc = new Array(8);
    for (let i = 0; i < 8; i++) nc[i] = perm[MOVE_CP[m][i]];
    cornerMove1[p * 18 + m] = permRank(nc);
  }
}
const permParity4 = new Uint8Array(N_PERM4);
for (let p = 0; p < N_PERM4; p++) {
  const perm = permUnrank(p, 4);
  let inv = 0;
  for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) if (perm[j] < perm[i]) inv++;
  permParity4[p] = inv % 2;
}

// Partial edge coordinates carried through phase1: the ordered positions of
// UD edges 0-2 and of UD edges 3-5 (1320 each), and the slice edges'
// positions with their order (495*24). Together with the corner coordinate
// they determine the phase2 coordinates at a phase1 goal.
const N_UDPART = 1320, N_SLICEFULL = 11880;
function udPartEncode(ep, firstEdge) {
  const pos = [0, 0, 0];
  for (let i = 0; i < 12; i++) {
    const e = ep[i] - firstEdge;
    if (e >= 0 && e < 3) pos[e] = i;
  }
  const a = pos[0];
  const b = pos[1] - (pos[1] > pos[0] ? 1 : 0);
  const c = pos[2] - (pos[2] > pos[0] ? 1 : 0) - (pos[2] > pos[1] ? 1 : 0);
  return a * 110 + b * 10 + c;
}
function udPartDecode(rank, firstEdge) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const a = Math.floor(rank / 110);
  const b = Math.floor((rank % 110) / 10);
  const c = rank % 10;
  const pos = [avail.splice(a, 1)[0], avail.splice(b, 1)[0], avail.splice(c, 1)[0]];
  const ep = new Array(12).fill(-1);
  for (let e = 0; e < 3; e++) ep[pos[e]] = firstEdge + e;
  let next = 0;
  for (let i = 0; i < 12; i++) {
    if (ep[i] !== -1) continue;
    while (next >= firstEdge && next < firstEdge + 3) next++;
    ep[i] = next++;
  }
  return ep;
}
const udMoveA = new Uint16Array(N_UDPART * 18);
const udMoveB = new Uint16Array(N_UDPART * 18);
for (let r = 0; r < N_UDPART; r++) {
  for (const [table, firstEdge] of [[udMoveA, 0], [udMoveB, 3]]) {
    const ep = udPartDecode(r, firstEdge);
    for (let m = 0; m < 18; m++) {
      const nep = new Array(12);
      for (let i = 0; i < 12; i++) nep[i] = ep[MOVE_EP[m][i]];
      table[r * 18 + m] = udPartEncode(nep, firstEdge);
    }
  }
}
function sliceFullEncode(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  const perm = pos.map((i) => ep[i] - 8);
  return sliceRank(ep) * 24 + permRank(perm);
}
const sliceFullMove = new Uint16Array(N_SLICEFULL * 18);
const comboOfFull = new Uint16Array(N_SLICEFULL);
const permOfFull = new Uint8Array(N_SLICEFULL);
for (let r = 0; r < N_SLICEFULL; r++) {
  const combo = Math.floor(r / 24);
  comboOfFull[r] = combo;
  permOfFull[r] = r % 24;
  const ep = sliceUnrank(combo);
  const perm = permUnrank(r % 24, 4);
  let slot = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) ep[i] = 8 + perm[slot++];
  for (let m = 0; m < 18; m++) {
    const nep = new Array(12);
    for (let i = 0; i < 12; i++) nep[i] = ep[MOVE_EP[m][i]];
    sliceFullMove[r * 18 + m] = sliceFullEncode(nep);
  }
}
// Positions of the three distinguished edges for every partial-coordinate
// rank, precomputed so assembling a phase2 edge permutation at a phase1
// goal is a few table reads.
const udPosTable = new Uint8Array(N_UDPART * 3);
for (let r = 0; r < N_UDPART; r++) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const a = Math.floor(r / 110);
  const b = Math.floor((r % 110) / 10);
  const c = r % 10;
  udPosTable[r * 3] = avail.splice(a, 1)[0];
  udPosTable[r * 3 + 1] = avail.splice(b, 1)[0];
  udPosTable[r * 3 + 2] = avail.splice(c, 1)[0];
}
// Phase2 edge permutation at a phase1 goal, assembled from the partial
// coordinates: UD edges 6 and 7 take the two UD positions left over, in the
// order the cube's permutation parity requires.
const ep8Scratch = new Int8Array(8);
function edgePermAtGoal(udA, udB, sP, cP) {
  ep8Scratch.fill(-1);
  for (let e = 0; e < 3; e++) ep8Scratch[udPosTable[udA * 3 + e]] = e;
  for (let e = 0; e < 3; e++) ep8Scratch[udPosTable[udB * 3 + e]] = 3 + e;
  let r0 = -1, r1 = -1;
  for (let i = 0; i < 8; i++) {
    if (ep8Scratch[i] === -1) { if (r0 === -1) r0 = i; else r1 = i; }
  }
  ep8Scratch[r0] = 6;
  ep8Scratch[r1] = 7;
  let rank = permRank(ep8Scratch);
  if (permParity8[rank] !== (permParity8[cP] ^ permParity4[sP])) {
    ep8Scratch[r0] = 7;
    ep8Scratch[r1] = 6;
    rank = permRank(ep8Scratch);
  }
  return rank;
}

// Pruning tables by BFS over pairs of coordinates.
function buildPrune(sizeA, sizeB, moveA, moveB, stride, moveCount, goalA, goalB) {
  const dist = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  const goal = goalA * sizeB + goalB;
  dist[goal] = 0;
  queue[tail++] = goal;
  while (head < tail) {
    const cur = queue[head++];
    const a = (cur / sizeB) | 0, b = cur % sizeB;
    const d = dist[cur] + 1;
    const aBase = a * stride, bBase = b * stride;
    for (let k = 0; k < moveCount; k++) {
      const idx = moveA[aBase + k] * sizeB + moveB[bBase + k];
      if (dist[idx] === 255) { dist[idx] = d; queue[tail++] = idx; }
    }
  }
  return dist;
}
const pruneTwistSlice = buildPrune(N_TWIST, N_SLICE, twistMove, sliceMove, 18, 18, 0, SLICE_GOAL);
const pruneFlipSlice = buildPrune(N_FLIP, N_SLICE, flipMove, sliceMove, 18, 18, 0, SLICE_GOAL);
const pruneCornerSlice = buildPrune(N_PERM8, N_PERM4, cornerMove2, slicePermMove2, 10, 10, 0, 0);
const pruneEdgeSlice = buildPrune(N_PERM8, N_PERM4, edgeMove2, slicePermMove2, 10, 10, 0, 0);

function h1(twist, flip, slice) {
  const a = pruneTwistSlice[twist * N_SLICE + slice];
  const b = pruneFlipSlice[flip * N_SLICE + slice];
  return a > b ? a : b;
}

// Exact phase1 distances for every (twist, flip, slice) state within 7
// moves of the phase1 goal, in a hash table built by BFS. In the last
// seven levels of a phase1 enumeration this replaces the pairwise pruning
// bounds with the true distance.
const P1_EXACT_DEPTH = 7;
const P1_SIZE = 1 << 24, P1_MASK = P1_SIZE - 1;
const p1HashKey = new Uint32Array(P1_SIZE);
const p1HashDist = new Uint8Array(P1_SIZE);
const p1KeyOf = (t, f, s) => (t * N_FLIP + f) * N_SLICE + s;
function p1Insert(key, dist) {
  let h = Math.imul(key, 2654435761) & P1_MASK;
  const stored = key + 1;
  while (p1HashKey[h] !== 0) {
    if (p1HashKey[h] === stored) return false;
    h = (h + 1) & P1_MASK;
  }
  p1HashKey[h] = stored;
  p1HashDist[h] = dist;
  return true;
}
// Exact phase1 distance of a state, or -1 when it is more than
// P1_EXACT_DEPTH moves from the phase1 goal. A small direct-mapped cache
// in front of the big table absorbs the repeated lookups an enumeration
// makes for states it reaches by many paths.
const P1_CACHE_SIZE = 1 << 19, P1_CACHE_MASK = P1_CACHE_SIZE - 1;
const p1CacheKey = new Uint32Array(P1_CACHE_SIZE);
const p1CacheDist = new Int8Array(P1_CACHE_SIZE);
function p1Lookup(t, f, s) {
  const key = (t * N_FLIP + f) * N_SLICE + s;
  const stored = key + 1;
  const hash = Math.imul(key, 2654435761);
  const ci = (hash >>> 16) & P1_CACHE_MASK;
  if (p1CacheKey[ci] === stored) return p1CacheDist[ci] - 2;
  let h = hash & P1_MASK;
  let dist = -1;
  while (p1HashKey[h] !== 0) {
    if (p1HashKey[h] === stored) { dist = p1HashDist[h]; break; }
    h = (h + 1) & P1_MASK;
  }
  p1CacheKey[ci] = stored;
  p1CacheDist[ci] = dist + 2;
  return dist;
}
{
  // Breadth-first by scanning the table itself level by level: every
  // slot whose distance is d-1 expands into level d. This needs no
  // frontier arrays, which at depth 7 would otherwise be the largest
  // allocation of the whole run.
  p1Insert(p1KeyOf(0, 0, SLICE_GOAL), 0);
  for (let d = 1; d <= P1_EXACT_DEPTH; d++) {
    for (let slot = 0; slot < P1_SIZE; slot++) {
      if (p1HashDist[slot] !== d - 1 || p1HashKey[slot] === 0) continue;
      const key = p1HashKey[slot] - 1;
      const s = key % N_SLICE;
      const f = Math.floor(key / N_SLICE) % N_FLIP;
      const t = Math.floor(key / (N_SLICE * N_FLIP));
      for (let m = 0; m < 18; m++) {
        p1Insert(p1KeyOf(twistMove[t * 18 + m], flipMove[f * 18 + m], sliceMove[s * 18 + m]), d);
      }
    }
  }
}

// Moves allowed after a given last face (6 = no last face): never the
// same face twice, opposite faces only in the order U D, R L, F B.
const ALLOWED1 = [];
for (let last = 0; last < 7; last++) {
  const list = [];
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (last !== 6 && (face === last || face === last - 3)) continue;
    list.push(m);
  }
  ALLOWED1.push(list);
}
const ALLOWED2 = [];
for (let last = 0; last < 7; last++) {
  const list = [];
  for (let k = 0; k < 10; k++) {
    const face = (P2_MOVES[k] / 3) | 0;
    if (last !== 6 && (face === last || face === last - 3)) continue;
    list.push(k);
  }
  ALLOWED2.push(list);
}

// Lower bounds on the moves still needed to finish the whole cube, used to
// steer phase1 toward prefixes whose phase2 will be short: the corner
// permutation's distance under all 18 moves, and the joint distance of the
// two UD-edge partial coordinates.
function bfsDist(size, moveTable, stride, moveCount, goal) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[goal] = 0;
  queue[tail++] = goal;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1;
    for (let k = 0; k < moveCount; k++) {
      const nx = moveTable[cur * stride + k];
      if (dist[nx] === 255) { dist[nx] = d; queue[tail++] = nx; }
    }
  }
  return dist;
}
const cornerDistFull = bfsDist(N_PERM8, cornerMove1, 18, 18, 0);

const udPairDist = (() => {
  const size = N_UDPART * N_UDPART;
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  const goal = 0 * N_UDPART + 363;
  dist[goal] = 0;
  queue[tail++] = goal;
  while (head < tail) {
    const cur = queue[head++];
    const a = Math.floor(cur / N_UDPART), b = cur % N_UDPART;
    const d = dist[cur] + 1;
    for (let m = 0; m < 18; m++) {
      const nx = udMoveA[a * 18 + m] * N_UDPART + udMoveB[b * 18 + m];
      if (dist[nx] === 255) { dist[nx] = d; queue[tail++] = nx; }
    }
  }
  return dist;
})();


// Meet-in-the-middle table for phase2: every phase2 state within 8 moves
// of solved, with one shortest move sequence packed into an integer. A
// phase2 search then only has to reach a state this table knows.
const MITM_DEPTH = 8;
const MITM_SIZE = 1 << 23, MITM_MASK = MITM_SIZE - 1;
const mitmLo = new Uint32Array(MITM_SIZE);
const mitmHi = new Uint8Array(MITM_SIZE).fill(255);
const mitmPacked = new Uint32Array(MITM_SIZE);
function mitmHash(cP, eP, sP) {
  return (Math.imul(cP, 2654435761) ^ Math.imul(eP, 40503) ^ Math.imul(sP, 97)) & MITM_MASK;
}
function mitmInsert(cP, eP, sP, code, dist) {
  const key = (cP * N_PERM8 + eP) * N_PERM4 + sP;
  const lo = key >>> 0, hi = Math.floor(key / 4294967296);
  let h = mitmHash(cP, eP, sP);
  while (mitmHi[h] !== 255) {
    if (mitmHi[h] === hi && mitmLo[h] === lo) return false;
    h = (h + 1) & MITM_MASK;
  }
  mitmHi[h] = hi;
  mitmLo[h] = lo;
  mitmPacked[h] = code * 16 + dist;
  return true;
}
// Packed (code*16+dist) for a phase2 state, or -1 when it is more than
// MITM_DEPTH moves from solved.
function mitmLookup(cP, eP, sP) {
  const key = (cP * N_PERM8 + eP) * N_PERM4 + sP;
  const lo = key >>> 0, hi = Math.floor(key / 4294967296);
  let h = mitmHash(cP, eP, sP);
  while (mitmHi[h] !== 255) {
    if (mitmHi[h] === hi && mitmLo[h] === lo) return mitmPacked[h];
    h = (h + 1) & MITM_MASK;
  }
  return -1;
}
{
  // Same slot-scanning breadth-first build as the phase1 table: no
  // frontier arrays, coordinates and the packed code recovered from
  // each slot of the level being expanded.
  mitmInsert(0, 0, 0, 1, 0);
  for (let d = 1; d <= MITM_DEPTH; d++) {
    for (let slot = 0; slot < MITM_SIZE; slot++) {
      if (mitmHi[slot] === 255) continue;
      const packed = mitmPacked[slot];
      if (packed % 16 !== d - 1) continue;
      const key = mitmLo[slot] + mitmHi[slot] * 4294967296;
      const sP = key % N_PERM4;
      const eP = Math.floor(key / N_PERM4) % N_PERM8;
      const cP = Math.floor(key / (N_PERM4 * N_PERM8));
      const code = Math.floor(packed / 16);
      for (let k = 0; k < 10; k++) {
        mitmInsert(
          cornerMove2[cP * 10 + k], edgeMove2[eP * 10 + k],
          slicePermMove2[sP * 10 + k], code * 10 + k, d);
      }
    }
  }
}
function h2(cPerm, ePerm, sPerm) {
  const a = pruneCornerSlice[cPerm * N_PERM4 + sPerm];
  const b = pruneEdgeSlice[ePerm * N_PERM4 + sPerm];
  return a > b ? a : b;
}

// --------------------------------------------------------------------- search

const TOTAL_NODE_BUDGET = 11000000;
const PASS1_BUDGET_PER_CUBE = 450000;
const P2_CAP_FIRST = 1500000;
const P2_CAP_IMPROVE = 120000;
const BATCH_SOLUTIONS = 500;
const BATCH_NODES = 800000;
const DEPTH_ALLOWANCE = 2500000;

const moveName = (m) => LETTERS[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Merge adjacent same-face moves (the phase1/phase2 junction can create
// them), repeatedly, so the counted length is the true length.
function normalizeSeq(seq) {
  const stack = [];
  for (const m of seq) {
    const face = (m / 3) | 0;
    if (stack.length > 0 && ((stack[stack.length - 1] / 3) | 0) === face) {
      const top = stack.pop();
      const quarters = ((top % 3) + 1 + (m % 3) + 1) % 4;
      if (quarters !== 0) stack.push(face * 3 + quarters - 1);
    } else {
      stack.push(m);
    }
  }
  return stack;
}
function invertSeq(seq) {
  const out = [];
  for (let i = seq.length - 1; i >= 0; i--) {
    const m = seq[i];
    const p = m % 3;
    out.push(((m / 3) | 0) * 3 + (p === 1 ? 1 : p === 0 ? 2 : 0));
  }
  return out;
}
function verifySeq(seq, origState) {
  const st = cloneState(origState);
  for (const m of seq) applyMove(st, m);
  return isSolved(st);
}

// Whole-cube rotations used to try the three phase axes.
const ROTATIONS = [
  { fwd: (v) => v.slice(), back: (v) => v.slice() },
  { fwd: (v) => rotAxis(v, 0, 1), back: (v) => rotAxis(v, 0, 3) },
  { fwd: (v) => rotAxis(v, 2, 1), back: (v) => rotAxis(v, 2, 3) },
];
function rotateFacelets(s, rot) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    const fl = FACELETS[i];
    const np = rot.fwd(fl.pos), nn = rot.fwd(fl.normal);
    const colorDir = FACE_DIR[LETTERS.indexOf(s[i])];
    out[FACELET_INDEX.get(vkey(np) + '|' + vkey(nn))] = dirLetter(rot.fwd(colorDir));
  }
  return out.join('');
}
function mapBackMove(m, rot) {
  const face = (m / 3) | 0;
  const origDir = rot.back(FACE_DIR[face]);
  const origFace = FACE_DIR.findIndex((d) => vkey(d) === vkey(origDir));
  return origFace * 3 + (m % 3);
}

// Candidate buffers, one row per search depth. Candidates stay in place;
// an insertion sort over their heuristic values fills an index order row.
const c1Move = new Int8Array(18 * 24), c1H = new Int8Array(18 * 24), c1Ord = new Int8Array(18 * 24);
const c1T = new Uint16Array(18 * 24), c1F = new Uint16Array(18 * 24), c1S = new Uint16Array(18 * 24);
const c1A = new Uint16Array(18 * 24), c1B = new Uint16Array(18 * 24), c1C = new Uint16Array(18 * 24);
const c2K = new Int8Array(10 * 24), c2H = new Int8Array(10 * 24), c2Ord = new Int8Array(10 * 24);
const c2C = new Uint16Array(10 * 24), c2E = new Uint16Array(10 * 24), c2S = new Uint16Array(10 * 24);
const sortCounts = new Int16Array(64);
function orderCandidates(count, base, hs, ord, maxH) {
  for (let h = 0; h <= maxH; h++) sortCounts[h] = 0;
  for (let i = 0; i < count; i++) sortCounts[hs[base + i]]++;
  let sum = 0;
  for (let h = 0; h <= maxH; h++) { const c = sortCounts[h]; sortCounts[h] = sum; sum += c; }
  for (let i = 0; i < count; i++) ord[base + sortCounts[hs[base + i]]++] = i;
}

// Solve one oriented variant of a cube. onSolution receives each complete
// variant-frame sequence that beats the shared best length so far.
function solveVariant(state, ctx, nodeLimit, onSolution, d1Cap) {
  const startTwist = twistOf(state.co);
  const startFlip = flipOf(state.eo);
  const startSlice = sliceRank(state.ep);
  const startCorner = permRank(state.cp);
  const startUdA = udPartEncode(state.ep, 0);
  const startUdB = udPartEncode(state.ep, 3);
  const startSliceFull = sliceFullEncode(state.ep);
  const path2 = new Int8Array(24);
  let attemptNodes = 0;
  let attemptCap = 0;
  let capped = false;

  let p2FoundLen = 0;
  function dfs2(rem, cP, eP, sP, hv, lastFace, depth) {
    ctx.nodes++;
    attemptNodes++;
    if (attemptNodes > attemptCap || ctx.nodes > nodeLimit) { capped = true; return false; }
    if (rem <= 10) {
      const packed = mitmLookup(cP, eP, sP);
      if (packed >= 0) {
        const dist = packed % 16;
        if (dist > rem) return false;
        // The table stores the scramble from solved to this state; the
        // solution is that sequence reversed with each move inverted.
        let code = Math.floor(packed / 16);
        const digits = [];
        while (code > 1) { digits.push(code % 10); code = Math.floor(code / 10); }
        digits.reverse();
        for (let i = 0; i < digits.length; i++) {
          const m = P2_MOVES[digits[digits.length - 1 - i]];
          const p = m % 3;
          path2[depth + i] = ((m / 3) | 0) * 3 + (p === 1 ? 1 : p === 0 ? 2 : 0);
        }
        p2FoundLen = depth + dist;
        return true;
      }
      if (rem <= MITM_DEPTH) return false;
    }
    if (rem === 0) return hv === 0;
    const base = depth * 10;
    const cBase = cP * 10, eBase = eP * 10, sBase = sP * 10;
    let count = 0;
    for (const k of ALLOWED2[lastFace]) {
      const nc = cornerMove2[cBase + k];
      const ne = edgeMove2[eBase + k];
      const ns = slicePermMove2[sBase + k];
      const a = pruneCornerSlice[nc * N_PERM4 + ns];
      const b = pruneEdgeSlice[ne * N_PERM4 + ns];
      const nh = a > b ? a : b;
      if (nh > rem - 1) continue;
      c2K[base + count] = k; c2H[base + count] = nh;
      c2C[base + count] = nc; c2E[base + count] = ne; c2S[base + count] = ns;
      count++;
    }
    for (let i = 0; i < count; i++) c2Ord[base + i] = i;
    for (let i = 1; i < count; i++) {
      const v = c2Ord[base + i];
      const hv = c2H[base + v];
      let j = i - 1;
      while (j >= 0 && c2H[base + c2Ord[base + j]] > hv) {
        c2Ord[base + j + 1] = c2Ord[base + j];
        j--;
      }
      c2Ord[base + j + 1] = v;
    }
    for (let i = 0; i < count; i++) {
      const ci = base + c2Ord[base + i];
      path2[depth] = P2_MOVES[c2K[ci]];
      if (dfs2(rem - 1, c2C[ci], c2E[ci], c2S[ci], c2H[ci],
        (path2[depth] / 3) | 0, depth + 1)) return true;
      if (capped) return false;
    }
    return false;
  }

  // Try to complete one phase1 prefix. Returns true when the node budget
  // for this variant is spent.
  function phase2Attempt(sol, d1) {
    const maxD2 = ctx.bestLen === Infinity ? 20 : ctx.bestLen - 1 - d1 + 2;
    if (maxD2 < sol.h2v) return false;
    attemptCap = ctx.bestLen === Infinity ? P2_CAP_FIRST : P2_CAP_IMPROVE;
    attemptNodes = 0;
    capped = false;
    const rootPacked = mitmLookup(sol.cP, sol.eP, sol.sP);
    if (rootPacked >= 0) {
      const dist = rootPacked % 16;
      if (dist <= maxD2) {
        let code = Math.floor(rootPacked / 16);
        const digits = [];
        while (code > 1) { digits.push(code % 10); code = Math.floor(code / 10); }
        digits.reverse();
        const seq = sol.path.slice();
        for (let i = digits.length - 1; i >= 0; i--) {
          const m = P2_MOVES[digits[i]];
          const p = m % 3;
          seq.push(((m / 3) | 0) * 3 + (p === 1 ? 1 : p === 0 ? 2 : 0));
        }
        onSolution(seq);
      }
      return false;
    }
    const startBound = Math.max(sol.h2v, MITM_DEPTH + 1);
    // The phase2 bound h2v is the max of two exact projection
    // distances, so the true phase2 length rarely exceeds it by more
    // than a few moves; searching far past it burns nodes on prefixes
    // whose completion would barely improve the incumbent anyway.
    const boundCap = ctx.bestLen === Infinity ? maxD2 : Math.min(maxD2, sol.h2v + 3);
    for (let bound = startBound; bound <= boundCap; bound++) {
      if (dfs2(bound, sol.cP, sol.eP, sol.sP, sol.h2v, 6, 0)) {
        const seq = sol.path.slice();
        for (let i = 0; i < p2FoundLen; i++) seq.push(path2[i]);
        onSolution(seq);
        return ctx.nodes > nodeLimit;
      }
      if (capped) return ctx.nodes > nodeLimit;
    }
    return false;
  }

  // Resumable phase1 enumeration at one fixed depth: an explicit stack in
  // typed arrays so the caller can pause it, try the phase1 prefixes found
  // so far in batches ordered by their phase2 lower bound, then resume.
  const fTwist = new Uint16Array(16), fFlip = new Uint16Array(16);
  const fSliceFull = new Uint16Array(16), fCorner = new Uint16Array(16);
  const fUdA = new Uint16Array(16), fUdB = new Uint16Array(16);
  const fLastFace = new Int8Array(16), fCount = new Int8Array(16), fIdx = new Int8Array(16);
  const path1 = new Int8Array(16);
  const seenG1 = new Set();
  function makePhase1Iterator(d1) {
    let sp = 0;
    function genCandidates(depth) {
      const rem = d1 - depth;
      const base = depth * 18;
      const twist = fTwist[depth], flip = fFlip[depth];
      const lastFace = fLastFace[depth];
      const tBase = twist * 18, fBase = flip * 18;
      const sBase = comboOfFull[fSliceFull[depth]] * 18;
      const cBase = fCorner[depth] * 18;
      const aBase = fUdA[depth] * 18, bBase = fUdB[depth] * 18;
      let count = 0;
      for (const m of ALLOWED1[lastFace]) {
        const nt = twistMove[tBase + m];
        const nf = flipMove[fBase + m];
        const ns = sliceMove[sBase + m];
        // The pairwise pruning tables reject most hopeless children
        // cheaply; the exact-distance table is consulted only for the
        // survivors, where it also supplies the true phase1 distance
        // for ordering.
        const pa = pruneTwistSlice[nt * N_SLICE + ns];
        const pb = pruneFlipSlice[nf * N_SLICE + ns];
        let nh = pa > pb ? pa : pb;
        if (nh > rem - 1) continue;
        if (rem - 1 <= P1_EXACT_DEPTH) {
          nh = p1Lookup(nt, nf, ns);
          if (nh < 0 || nh > rem - 1) continue;
        }
        const childC = cornerMove1[cBase + m];
        const childA = udMoveA[aBase + m];
        const childB = udMoveB[bBase + m];
        // Lower bound on all moves still needed from the child state:
        // phase1's own bound, the corner permutation's distance, and the
        // UD edges' joint distance. It steers the enumeration toward
        // prefixes with short phase2 completions and prunes hopeless ones.
        let lb = nh;
        const cd = cornerDistFull[childC];
        if (cd > lb) lb = cd;
        // The UD bound rarely beats the corner bound by much; consult
        // it only when it could plausibly raise the bound.
        if (cd <= nh + 3) {
          const ud = udPairDist[childA * N_UDPART + childB];
          if (ud > lb) lb = ud;
        }
        if (ctx.bestLen !== Infinity && depth + 1 + lb - 2 >= ctx.bestLen) continue;
        c1Move[base + count] = m; c1H[base + count] = lb;
        c1T[base + count] = nt; c1F[base + count] = nf; c1S[base + count] = ns;
        c1A[base + count] = childA;
        c1B[base + count] = childB;
        c1C[base + count] = childC;
        count++;
      }
      // Insertion sort of the candidate indices by bound (at most a
      // dozen candidates, so this beats a counting sort's fixed cost).
      for (let i = 0; i < count; i++) c1Ord[base + i] = i;
      for (let i = 1; i < count; i++) {
        const v = c1Ord[base + i];
        const hv = c1H[base + v];
        let j = i - 1;
        while (j >= 0 && c1H[base + c1Ord[base + j]] > hv) {
          c1Ord[base + j + 1] = c1Ord[base + j];
          j--;
        }
        c1Ord[base + j + 1] = v;
      }
      fCount[depth] = count;
      fIdx[depth] = 0;
    }
    function pushFrame(depth, twist, flip, sFull, cPerm, udA, udB, lastFace) {
      fTwist[depth] = twist; fFlip[depth] = flip; fSliceFull[depth] = sFull;
      fCorner[depth] = cPerm; fUdA[depth] = udA; fUdB[depth] = udB;
      fLastFace[depth] = lastFace;
      sp = depth + 1;
      if (depth < d1) genCandidates(depth);
    }
    pushFrame(0, startTwist, startFlip, startSliceFull, startCorner, startUdA, startUdB, 6);
    return {
      // Next phase1 solution {path, cP, eP, sP, h2v}, or null when the
      // enumeration at this depth is exhausted.
      next() {
        while (sp > 0) {
          const depth = sp - 1;
          if (depth === d1) {
            const cP = fCorner[depth];
            const sP = permOfFull[fSliceFull[depth]];
            const eP = edgePermAtGoal(fUdA[depth], fUdB[depth], sP, cP);
            const h2v = h2(cP, eP, sP);
            const sol = { path: Array.from(path1.subarray(0, d1)), cP, eP, sP, h2v };
            sp--;
            return sol;
          }
          if (fIdx[depth] >= fCount[depth]) { sp--; continue; }
          const base = depth * 18;
          const ci = base + c1Ord[base + fIdx[depth]++];
          const m = c1Move[ci];
          const childSFull = sliceFullMove[fSliceFull[depth] * 18 + m];
          ctx.nodes++;
          if (ctx.nodes > nodeLimit) return null;
          path1[depth] = m;
          pushFrame(depth + 1, c1T[ci], c1F[ci], childSFull, c1C[ci], c1A[ci], c1B[ci],
            (m / 3) | 0);
        }
        return null;
      },
    };
  }

  const d1min = h1(startTwist, startFlip, startSlice);
  // The depth cap can run one or two past the coordinate graph's
  // diameter of 12: a specific G1 state can sit 13 moves away even
  // though some G1 state is always within 12, and a 13-move prefix
  // with a short phase2 can beat every 12-move decomposition. The
  // deeper caps are only worth their cost once a good incumbent
  // length is known to prune against, so pass 2 raises the cap.
  for (let d1 = d1min; d1 <= d1Cap; d1++) {
    if (ctx.bestLen !== Infinity && d1 > ctx.bestLen) break;
    if (ctx.bestLen <= 14) break;
    const iterator = makePhase1Iterator(d1);
    const depthStart = ctx.nodes;
    let exhausted = false;
    while (!exhausted) {
      const batch = [];
      const batchStart = ctx.nodes;
      while (batch.length < BATCH_SOLUTIONS &&
        ctx.nodes - batchStart < BATCH_NODES && ctx.nodes <= nodeLimit) {
        const sol = iterator.next();
        if (sol === null) { exhausted = true; break; }
        if (d1 + sol.h2v - 2 >= ctx.bestLen) continue;
        const key = (sol.cP * N_PERM8 + sol.eP) * N_PERM4 + sol.sP;
        if (seenG1.has(key)) continue;
        seenG1.add(key);
        batch.push(sol);
      }
      if (batch.length === 0) break;
      batch.sort((a, b) => {
        if (a.h2v !== b.h2v) return a.h2v - b.h2v;
        for (let i = 0; i < a.path.length; i++) {
          if (a.path[i] !== b.path[i]) return a.path[i] - b.path[i];
        }
        return 0;
      });
      let spent = false;
      for (const sol of batch) {
        if (d1 + sol.h2v - 2 >= ctx.bestLen) continue;
        if (phase2Attempt(sol, d1)) { spent = true; break; }
        if (ctx.bestLen <= 14) break;
      }
      if (spent || ctx.nodes > nodeLimit || ctx.bestLen <= 14) break;
      if (ctx.bestLen !== Infinity && ctx.nodes - depthStart > DEPTH_ALLOWANCE) break;
    }
    if (ctx.nodes > nodeLimit) break;
  }
}

const VARIANTS = [
  { rot: 0, inv: false }, { rot: 0, inv: true },
  { rot: 1, inv: false }, { rot: 2, inv: false },
  { rot: 1, inv: true }, { rot: 2, inv: true },
];

// Lower bound on the solution length of a cubie state, from the same
// tables the search prunes with.
function stateLowerBound(state) {
  const twist = twistOf(state.co);
  const flip = flipOf(state.eo);
  const slice = sliceRank(state.ep);
  let lb = p1Lookup(twist, flip, slice);
  if (lb < 0) lb = h1(twist, flip, slice);
  const cd = cornerDistFull[permRank(state.cp)];
  if (cd > lb) lb = cd;
  const ud = udPairDist[udPartEncode(state.ep, 0) * N_UDPART + udPartEncode(state.ep, 3)];
  if (ud > lb) lb = ud;
  return lb;
}

// Run the variant searches for one cube state (given as facelets) under a
// shared ctx, mapping every solution back to the original frame.
// Variants run in order of increasing root lower bound, each with an
// equal share of the remaining budget (unused share flows to the
// variants after it), and one whose bound cannot beat the incumbent
// is skipped entirely.
function runVariants(facelets, origState, ctx, variants, d1Cap) {
  const prepared = variants.map((variant, idx) => {
    const rot = ROTATIONS[variant.rot];
    let state = parseCube(rotateFacelets(facelets, rot));
    if (variant.inv) state = inverseState(state);
    return { variant, rot, state, idx, lb: stateLowerBound(state) };
  });
  prepared.sort((a, b) => (a.lb - b.lb) || (a.idx - b.idx));
  for (let vi = 0; vi < prepared.length; vi++) {
    if (ctx.bestLen <= 14 || ctx.nodes > ctx.budget) break;
    const { variant, rot, state, lb } = prepared[vi];
    if (lb - 2 >= ctx.bestLen) continue;
    const share = Math.ceil((ctx.budget - ctx.nodes) / (prepared.length - vi));
    const nodeLimit = Math.min(ctx.budget, ctx.nodes + share);
    solveVariant(state, ctx, nodeLimit, (seqVariant) => {
      let seq = seqVariant;
      if (variant.inv) seq = invertSeq(seq);
      seq = normalizeSeq(seq.map((m) => mapBackMove(m, rot)));
      if (seq.length < ctx.bestLen && verifySeq(seq, origState)) {
        ctx.bestLen = seq.length;
        ctx.bestSeq = seq;
      }
    }, d1Cap);
  }
}

function solveCube(facelets, budget, seedSeq, d1Cap) {
  const origState = parseCube(facelets);
  if (isSolved(origState)) return { seq: [], nodes: 0 };
  const ctx = {
    nodes: 0, budget,
    bestLen: seedSeq ? seedSeq.length : Infinity,
    bestSeq: seedSeq ?? null,
  };
  try {
    runVariants(facelets, origState, ctx, VARIANTS, d1Cap);
  } catch {
    // A variant search must never take the whole run down with it:
    // keep whatever incumbent exists and fall through to the plain
    // identity-axis run below.
  }
  if (ctx.bestSeq === null) {
    // Defensive fallback: a plain identity-axis run with a large budget.
    ctx.budget += 40000000;
    solveVariant(origState, ctx, ctx.budget, (seqVariant) => {
      const seq = normalizeSeq(seqVariant);
      if (seq.length < ctx.bestLen && verifySeq(seq, origState)) {
        ctx.bestLen = seq.length;
        ctx.bestSeq = seq;
      }
    }, 12);
  }
  return { seq: ctx.bestSeq ?? [], nodes: ctx.nodes };
}

// A cube.txt the generator could have written: 54 facelets over the
// letters URFDLB, nine of each. Anything else is treated as a plain
// parse attempt anyway (parseCube is the authority), but the shape
// check keeps a truncated or misread file from reaching the search
// disguised as a hard cube.
function looksLikeCube(facelets) {
  if (facelets.length !== 54) return false;
  const counts = { U: 0, R: 0, F: 0, D: 0, L: 0, B: 0 };
  for (const ch of facelets) {
    if (!(ch in counts)) return false;
    counts[ch]++;
  }
  return Object.values(counts).every((n) => n === 9);
}

// ----------------------------------------------------------------------- main

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(IN_DIR).sort();
const cubes = ids
  .filter((id) => existsSync(join(IN_DIR, id, 'cube.txt')))
  .map((id) => ({
    id,
    facelets: readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim(),
  }));

// Answers are written as soon as a cube has one and overwritten when a
// shorter one is found, so even a late failure leaves a complete,
// valid set of answer files behind instead of none.
function writeResult(cube, seq) {
  const outDir = join(OUT_DIR, cube.id);
  mkdirSync(outDir, { recursive: true });
  chmodSync(outDir, 0o755);
  const outFile = join(outDir, 'solution.txt');
  writeFileSync(outFile, seq.map(moveName).join(' ') + '\n');
  chmodSync(outFile, 0o644);
}
// Pass 1: a shallow equal share for every cube, enough to establish a
// good incumbent length. Pass 2: the remaining node budget goes to the
// cubes still furthest from a short solution, weighted by their current
// length, hardest first, with the deeper phase1 cap. Budget a cube does
// not spend (its search exhausted) is redistributed to the cubes that
// are still hungry, round after round, until the budget is spent.
const results = new Map();
let nodesUsed = 0;
for (const cube of cubes) {
  if (!looksLikeCube(cube.facelets)) {
    // Not a cube the generator could have written: still leave an
    // answer file, and spend no search on it.
    results.set(cube.id, { seq: [], nodes: 0 });
    writeResult(cube, []);
    continue;
  }
  const r = solveCube(cube.facelets, PASS1_BUDGET_PER_CUBE, null, 11);
  results.set(cube.id, r);
  nodesUsed += r.nodes;
  writeResult(cube, r.seq);
}
let remaining = TOTAL_NODE_BUDGET - nodesUsed;
while (remaining > 0) {
  const weighted = cubes
    .map((cube) => {
      const excess = Math.max(0, results.get(cube.id).seq.length - 14);
      return { cube, w: excess * excess };
    })
    .filter((x) => x.w > 0)
    .sort((a, b) => b.w - a.w || (a.cube.id < b.cube.id ? -1 : 1));
  const totalW = weighted.reduce((sum, x) => sum + x.w, 0);
  if (totalW === 0) break;
  let spentThisRound = 0;
  let anyHungry = false;
  const roundRemaining = remaining;
  for (const { cube, w } of weighted) {
    if (remaining <= 0) break;
    const share = Math.min(remaining, Math.max(200000, Math.floor((roundRemaining * w) / totalW)));
    const seed = results.get(cube.id).seq;
    const r = solveCube(cube.facelets, share, seed.length > 0 ? seed : null, 13);
    if (r.seq.length > 0 && (seed.length === 0 || r.seq.length < seed.length)) {
      results.set(cube.id, r);
      writeResult(cube, r.seq);
    }
    remaining -= r.nodes;
    spentThisRound += r.nodes;
    if (r.nodes >= share * 0.98) anyHungry = true;
  }
  if (!anyHungry || spentThisRound === 0) break;
}
for (const cube of cubes) {
  writeResult(cube, results.get(cube.id).seq);
}
