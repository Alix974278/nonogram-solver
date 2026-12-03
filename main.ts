// Nonogram solver, written from scratch for the make.fun bounty
// "Build the best nonogram solver" (nonogram-solver-01-run-20261202).
//
// Approach: exact line solving by dynamic programming, iterated to a fixed
// point over all rows and columns, plus deterministic backtracking search
// (most-constrained line first, filled branch before empty branch).
//
// Determinism: the search is budgeted purely by counted work (line solves
// and search nodes), never by the wall clock. No Date, no Math.random, no
// environment-dependent branching, so two runs write byte-identical output.
// Every instance always gets a well-formed grid, even if the work budget
// runs out before the search finishes.
//
// Run: node main.ts, with MAKEFUN_INPUT_DIR (default /input) holding
// <id>/puzzle.txt and MAKEFUN_OUTPUT_DIR (default /output) receiving
// <id>/solution.txt. Node 22 runs this file directly (erasable TS only).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

const DEBUG = process.env.NONOGRAM_DEBUG === '1';

// Work budgets, counted in operations. Shared across the whole set so the
// 60-second wall budget for all ten instances is respected by work, not time.
const budget = {
  lineSolves: 0,
  nodes: 0,
  lineSolveCap: 1_200_000,
  nodeCap: 600_000,
  exhausted: false,
};
// Per-instance caps, so one hard puzzle cannot starve the rest of the set
// (and the whole set stays well inside its 60-second wall budget: the
// 60-70 tier is not crackable by this class of solver in the time allowed,
// as the kit's own reference search confirms, so big instances get a fair
// but bounded attempt and the run moves on).
const NODE_CAP_PER_INSTANCE = 40_000;
const LINE_SOLVE_CAP_PER_INSTANCE = 50_000;

interface Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const raw = text.replace(/\r/g, '').trimEnd().split('\n');
  const [w, h] = raw[0].trim().split(/\s+/).map(Number);
  const parseClue = (s: string): number[] => {
    const t = (s ?? '').trim();
    return t === '' || t === '0' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = raw.slice(1, 1 + h).map(parseClue);
  const cols = raw.slice(1 + h, 1 + h + w).map(parseClue);
  return { w, h, rows, cols };
}

// ---------------------------------------------------------------------------
// Exact line solver.
//
// For one line (length n, clue blocks b[0..k-1]) and the currently known
// cells, deduce every cell that is the same in all placements consistent
// with the known cells. Two DP tables:
//   F[i][j]: the first j blocks fit inside cells [0, i) (the last one ends
//            at or before i-1).
//   G[i][j]: blocks j..k-1 fit inside cells [i, n).
// A cell can be empty iff some split F[c][j] && G[c+1][j] holds; it can be
// filled iff some block j has a valid start s covering it. A valid start
// needs a closed prefix before it (with the separator cell empty), fillable
// block cells, and an open suffix after it (with the separator cell empty,
// or the line's edge). If a cell can be neither, or the line admits no
// placement at all, the line is contradictory.
// ---------------------------------------------------------------------------

let fBuf = new Uint8Array(0);
let gBuf = new Uint8Array(0);
let ePref = new Int32Array(0);
let fPref = new Int32Array(0);
let diff = new Int32Array(0);

function ensureScratch(n: number, k: number): void {
  const need = (n + 1) * (k + 1);
  if (fBuf.length < need) {
    fBuf = new Uint8Array(need * 2 + 16);
    gBuf = new Uint8Array(need * 2 + 16);
  }
  if (ePref.length < n + 1) {
    ePref = new Int32Array(n + 1);
    fPref = new Int32Array(n + 1);
    diff = new Int32Array(n + 2);
  }
}

/** Deduce forced cells of one line. Returns false on contradiction. */
function lineDeduce(line: Int8Array, clue: number[], out: Int8Array): boolean {
  const n = line.length;
  const k = clue.length;
  const stride = k + 1;
  ensureScratch(n, k);
  const F = fBuf;
  const G = gBuf;

  ePref[0] = 0;
  fPref[0] = 0;
  for (let i = 0; i < n; i++) {
    ePref[i + 1] = ePref[i] + (line[i] === EMPTY ? 1 : 0);
    fPref[i + 1] = fPref[i] + (line[i] === FILLED ? 1 : 0);
  }
  // Block [s, s+b) is fillable iff it holds no known-empty cell.
  const fillable = (s: number, b: number): boolean => ePref[s + b] - ePref[s] === 0;

  // F table. (Row 0 must be reset every call: the scratch buffers are
  // reused across lines, so stale entries would corrupt the result.)
  F[0] = 1;
  for (let j = 1; j <= k; j++) F[j] = 0;
  for (let i = 1; i <= n; i++) {
    F[i * stride] = F[(i - 1) * stride] === 1 && line[i - 1] !== FILLED ? 1 : 0;
  }
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= k; j++) {
      let v = 0;
      // Cell i-1 empty: extend the prefix by one empty cell.
      if (F[(i - 1) * stride + j] === 1 && line[i - 1] !== FILLED) v = 1;
      // Block j-1 ends at i-1, with an empty separator cell before it.
      if (v === 0) {
        const b = clue[j - 1];
        const s = i - b;
        if (s >= 0 && fillable(s, b)) {
          if (s === 0 ? j - 1 === 0 : F[(s - 1) * stride + (j - 1)] === 1 && line[s - 1] !== FILLED) v = 1;
        }
      }
      F[i * stride + j] = v;
    }
  }

  // Whole-line consistency.
  if (F[n * stride + k] !== 1) return false;

  // G table. (Row n must be reset every call, same reuse reason as F.)
  G[n * stride + k] = 1;
  for (let j = 0; j < k; j++) G[n * stride + j] = 0;
  for (let i = n - 1; i >= 0; i--) {
    G[i * stride + k] = G[(i + 1) * stride + k] === 1 && line[i] !== FILLED ? 1 : 0;
  }
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let v = 0;
      // Cell i empty: shrink the suffix by one empty cell.
      if (G[(i + 1) * stride + j] === 1 && line[i] !== FILLED) v = 1;
      // Block j starts at i, with an empty separator cell after it.
      if (v === 0) {
        const b = clue[j];
        const e = i + b;
        if (e <= n && fillable(i, b)) {
          if (e === n ? j + 1 === k : G[(e + 1) * stride + (j + 1)] === 1 && line[e] !== FILLED) v = 1;
        }
      }
      G[i * stride + j] = v;
    }
  }

  // Which cells can be filled: valid block starts, marked via a diff array.
  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      const before = s === 0 ? j === 0 : F[(s - 1) * stride + j] === 1 && line[s - 1] !== FILLED;
      if (!before || !fillable(s, b)) continue;
      const e = s + b;
      const after = e === n ? j + 1 === k : G[(e + 1) * stride + (j + 1)] === 1 && line[e] !== FILLED;
      if (!after) continue;
      diff[s] += 1;
      diff[e] -= 1;
    }
  }

  let cover = 0;
  for (let c = 0; c < n; c++) {
    cover += diff[c];
    const canFill = cover > 0;
    let canEmpty = false;
    for (let j = 0; j <= k; j++) {
      if (F[c * stride + j] === 1 && G[(c + 1) * stride + j] === 1) {
        canEmpty = true;
        break;
      }
    }
    if (line[c] === FILLED) {
      if (!canFill) return false;
      out[c] = FILLED;
    } else if (line[c] === EMPTY) {
      if (!canEmpty) return false;
      out[c] = EMPTY;
    } else if (canFill && !canEmpty) {
      out[c] = FILLED;
    } else if (canEmpty && !canFill) {
      out[c] = EMPTY;
    } else if (!canFill && !canEmpty) {
      return false;
    } else {
      out[c] = UNKNOWN;
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation + backtracking over one puzzle.
// ---------------------------------------------------------------------------

const PROP_OK = 0;
const PROP_CONTRADICTION = 1;
const PROP_EXHAUSTED = 2;
const PROP_INSTANCE_EXHAUSTED = 3;

class Instance {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
  grid: Int8Array;
  lineBuf: Int8Array;
  outBuf: Int8Array;
  rowDirty: Uint8Array;
  colDirty: Uint8Array;
  rowUnk: Int16Array;
  colUnk: Int16Array;
  queue: number[];
  lineSolves = 0;
  nodes = 0;
  lineSolveStart = 0;

  constructor(p: Puzzle) {
    this.w = p.w;
    this.h = p.h;
    this.rows = p.rows;
    this.cols = p.cols;
    this.grid = new Int8Array(p.w * p.h).fill(UNKNOWN);
    const m = Math.max(p.w, p.h);
    this.lineBuf = new Int8Array(m);
    this.outBuf = new Int8Array(m);
    this.rowDirty = new Uint8Array(p.h);
    this.colDirty = new Uint8Array(p.w);
    this.rowUnk = new Int16Array(p.h).fill(p.w);
    this.colUnk = new Int16Array(p.w).fill(p.h);
    this.queue = [];
  }

  markAllDirty(): void {
    this.rowDirty.fill(1);
    this.colDirty.fill(1);
    this.queue.length = 0;
    for (let y = 0; y < this.h; y++) this.queue.push(y);
    for (let x = 0; x < this.w; x++) this.queue.push(this.h + x);
  }

  markCellDirty(y: number, x: number): void {
    if (!this.rowDirty[y]) {
      this.rowDirty[y] = 1;
      this.queue.push(y);
    }
    if (!this.colDirty[x]) {
      this.colDirty[x] = 1;
      this.queue.push(this.h + x);
    }
  }

  snapshot(): { grid: Int8Array; rowDirty: Uint8Array; colDirty: Uint8Array; rowUnk: Int16Array; colUnk: Int16Array; queue: number[] } {
    return {
      grid: this.grid.slice(),
      rowDirty: this.rowDirty.slice(),
      colDirty: this.colDirty.slice(),
      rowUnk: this.rowUnk.slice(),
      colUnk: this.colUnk.slice(),
      queue: this.queue.slice(),
    };
  }

  restore(s: { grid: Int8Array; rowDirty: Uint8Array; colDirty: Uint8Array; rowUnk: Int16Array; colUnk: Int16Array; queue: number[] }): void {
    this.grid.set(s.grid);
    this.rowDirty.set(s.rowDirty);
    this.colDirty.set(s.colDirty);
    this.rowUnk.set(s.rowUnk);
    this.colUnk.set(s.colUnk);
    this.queue = s.queue.slice();
  }
}

function propagate(inst: Instance): number {
  const { w, h, grid } = inst;
  while (inst.queue.length > 0) {
    const id = inst.queue.pop()!;
    if (budget.lineSolves >= budget.lineSolveCap) {
      budget.exhausted = true;
      return PROP_EXHAUSTED;
    }
    if (inst.lineSolves >= LINE_SOLVE_CAP_PER_INSTANCE) {
      return PROP_INSTANCE_EXHAUSTED;
    }
    if (id < h) {
      inst.rowDirty[id] = 0;
      for (let x = 0; x < w; x++) inst.lineBuf[x] = grid[id * w + x];
      if (!lineDeduce(inst.lineBuf.subarray(0, w), inst.rows[id], inst.outBuf.subarray(0, w))) {
        return PROP_CONTRADICTION;
      }
      inst.lineSolves++;
      budget.lineSolves++;
      for (let x = 0; x < w; x++) {
        const v = inst.outBuf[x];
        const idx = id * w + x;
        if (v !== UNKNOWN && grid[idx] === UNKNOWN) {
          grid[idx] = v;
          inst.rowUnk[id]--;
          inst.colUnk[x]--;
          if (!inst.colDirty[x]) {
            inst.colDirty[x] = 1;
            inst.queue.push(h + x);
          }
        }
      }
    } else {
      const x = id - h;
      inst.colDirty[x] = 0;
      for (let y = 0; y < h; y++) inst.lineBuf[y] = grid[y * w + x];
      if (!lineDeduce(inst.lineBuf.subarray(0, h), inst.cols[x], inst.outBuf.subarray(0, h))) {
        return PROP_CONTRADICTION;
      }
      inst.lineSolves++;
      budget.lineSolves++;
      for (let y = 0; y < h; y++) {
        const v = inst.outBuf[y];
        const idx = y * w + x;
        if (v !== UNKNOWN && grid[idx] === UNKNOWN) {
          grid[idx] = v;
          inst.rowUnk[y]--;
          inst.colUnk[x]--;
          if (!inst.rowDirty[y]) {
            inst.rowDirty[y] = 1;
            inst.queue.push(y);
          }
        }
      }
    }
  }
  return PROP_OK;
}

/** An unknown cell at the crossing of the most-constrained row and column (-1 if solved). */
function pickCell(inst: Instance): number {
  const { w, h, grid, rowUnk, colUnk } = inst;
  let bestRow = -1;
  let bestRowUnk = Infinity;
  for (let y = 0; y < h; y++) {
    if (rowUnk[y] > 0 && rowUnk[y] < bestRowUnk) {
      bestRowUnk = rowUnk[y];
      bestRow = y;
    }
  }
  if (bestRow === -1) return -1;
  let best = -1;
  let bestColUnk = Infinity;
  for (let x = 0; x < w; x++) {
    if (grid[bestRow * w + x] === UNKNOWN && colUnk[x] < bestColUnk) {
      bestColUnk = colUnk[x];
      best = bestRow * w + x;
    }
  }
  return best;
}

// Per-probe work cap, so probing cannot eat the whole instance budget.
const PROBE_LINE_SOLVE_CAP = 60_000;

interface BranchOutcome {
  result: number;
  diff: Int8Array | null;
}

/**
 * Try setting one cell to v in a scratch copy of the state and propagate.
 * Returns the outcome plus, on success, the cells the branch determined
 * (UNKNOWN elsewhere). Restores the state before returning.
 */
function tryBranch(inst: Instance, idx: number, v: number): BranchOutcome {
  const snap = inst.snapshot();
  const y = Math.floor(idx / inst.w);
  const x = idx % inst.w;
  inst.grid[idx] = v;
  inst.rowUnk[y]--;
  inst.colUnk[x]--;
  inst.markCellDirty(y, x);
  const p = propagate(inst);
  let diff: Int8Array | null = null;
  if (p === PROP_OK) {
    diff = new Int8Array(inst.grid.length);
    for (let i = 0; i < inst.grid.length; i++) {
      diff[i] = snap.grid[i] === UNKNOWN && inst.grid[i] !== UNKNOWN ? inst.grid[i] : UNKNOWN;
    }
  }
  inst.restore(snap);
  return { result: p, diff };
}

function applyForced(inst: Instance, idx: number, v: number): number {
  const y = Math.floor(idx / inst.w);
  const x = idx % inst.w;
  inst.grid[idx] = v;
  inst.rowUnk[y]--;
  inst.colUnk[x]--;
  inst.markCellDirty(y, x);
  return propagate(inst);
}

/**
 * Probing (singleton consistency): for every unknown cell, try both values
 * with full propagation. A value that contradicts is ruled out, so the cell
 * is forced to the other value. Cells determined in BOTH branches are forced
 * too (they hold whichever value the cell takes). Repeats until a full pass
 * fixes nothing. Returns PROP_OK, PROP_CONTRADICTION or PROP_EXHAUSTED.
 * Stops early (PROP_OK) when the probe work cap is reached.
 */
function probe(inst: Instance): number {
  const startSolves = budget.lineSolves;
  let changed = true;
  while (changed) {
    changed = false;
    for (let idx = 0; idx < inst.w * inst.h; idx++) {
      if (budget.lineSolves - startSolves > PROBE_LINE_SOLVE_CAP) return PROP_OK;
      if (inst.grid[idx] !== UNKNOWN) continue;
      const r1 = tryBranch(inst, idx, FILLED);
      if (r1.result === PROP_EXHAUSTED) return PROP_EXHAUSTED;
      if (r1.result === PROP_INSTANCE_EXHAUSTED) return PROP_OK;
      if (r1.result === PROP_CONTRADICTION) {
        const p = applyForced(inst, idx, EMPTY);
        if (p !== PROP_OK) return p;
        changed = true;
        continue;
      }
      const r2 = tryBranch(inst, idx, EMPTY);
      if (r2.result === PROP_EXHAUSTED) return PROP_EXHAUSTED;
      if (r2.result === PROP_INSTANCE_EXHAUSTED) return PROP_OK;
      if (r2.result === PROP_CONTRADICTION) {
        const p = applyForced(inst, idx, FILLED);
        if (p !== PROP_OK) return p;
        changed = true;
        continue;
      }
      if (r1.diff && r2.diff) {
        let anyNew = false;
        for (let j = 0; j < inst.grid.length; j++) {
          if (j === idx) continue;
          const d1 = r1.diff[j];
          if (d1 !== UNKNOWN && d1 === r2.diff[j] && inst.grid[j] === UNKNOWN) {
            const y = Math.floor(j / inst.w);
            const x = j % inst.w;
            inst.grid[j] = d1;
            inst.rowUnk[y]--;
            inst.colUnk[x]--;
            inst.markCellDirty(y, x);
            anyNew = true;
          }
        }
        if (anyNew) {
          const p = propagate(inst);
          if (p !== PROP_OK) return p;
          changed = true;
        }
      }
    }
  }
  return PROP_OK;
}

const SEARCH_SOLVED = 1;
const SEARCH_FAILED = 0;
const SEARCH_EXHAUSTED = 2;

function search(inst: Instance): number {
  if (budget.exhausted || budget.nodes >= budget.nodeCap) {
    budget.exhausted = true;
    return SEARCH_EXHAUSTED;
  }
  if (inst.nodes >= NODE_CAP_PER_INSTANCE) {
    return SEARCH_EXHAUSTED;
  }
  budget.nodes++;
  inst.nodes++;
  const p = propagate(inst);
  if (p === PROP_EXHAUSTED || p === PROP_INSTANCE_EXHAUSTED) return SEARCH_EXHAUSTED;
  if (p === PROP_CONTRADICTION) return SEARCH_FAILED;
  // Probing at every node: single-cell lookahead that rules out values and
  // forces cells both branches agree on. This is what makes the search
  // tractable on the large puzzles (without it, wrong guesses are only
  // detected dozens of levels deeper).
  const pr = probe(inst);
  if (pr === PROP_EXHAUSTED) return SEARCH_EXHAUSTED;
  if (pr === PROP_CONTRADICTION) return SEARCH_FAILED;
  const cell = pickCell(inst);
  if (cell === -1) return SEARCH_SOLVED;
  const y = Math.floor(cell / inst.w);
  const x = cell % inst.w;
  for (const v of [FILLED, EMPTY]) {
    const snap = inst.snapshot();
    inst.grid[cell] = v;
    inst.rowUnk[y]--;
    inst.colUnk[x]--;
    inst.markCellDirty(y, x);
    const r = search(inst);
    if (r === SEARCH_SOLVED) return SEARCH_SOLVED;
    if (r === SEARCH_EXHAUSTED) return SEARCH_EXHAUSTED;
    inst.restore(snap);
  }
  return SEARCH_FAILED;
}

function solveInstance(p: Puzzle): { grid: Int8Array; solved: boolean; nodes: number; lineSolves: number } {
  // Plain propagation first, then probing: the fallback grid if the search
  // budget runs out.
  const base = new Instance(p);
  base.markAllDirty();
  const pr = propagate(base);
  if (pr === PROP_EXHAUSTED) {
    const fb = base.grid.slice();
    for (let i = 0; i < fb.length; i++) if (fb[i] === UNKNOWN) fb[i] = EMPTY;
    return { grid: fb, solved: false, nodes: 0, lineSolves: base.lineSolves };
  }
  const pp = probe(base);
  if (pp === PROP_EXHAUSTED || pp === PROP_CONTRADICTION) {
    const fb = base.grid.slice();
    for (let i = 0; i < fb.length; i++) if (fb[i] === UNKNOWN) fb[i] = EMPTY;
    return { grid: fb, solved: false, nodes: 0, lineSolves: base.lineSolves };
  }
  const fallback = base.grid.slice();
  let unk = 0;
  for (let i = 0; i < fallback.length; i++) {
    if (fallback[i] === UNKNOWN) { unk++; fallback[i] = EMPTY; }
  }
  if (DEBUG) console.error(`  base propagate+probe: unknowns=${unk}`);
  if (unk === 0) {
    return { grid: base.grid, solved: true, nodes: 0, lineSolves: base.lineSolves };
  }
  const solvesBefore = budget.lineSolves;
  const inst = new Instance(p);
  inst.grid.set(base.grid);
  inst.rowUnk.set(base.rowUnk);
  inst.colUnk.set(base.colUnk);
  // The base grid is already a propagation fixed point: start the search
  // with an empty queue instead of re-solving every line.
  const r = search(inst);
  const lineSolves = budget.lineSolves - solvesBefore;
  if (r === SEARCH_SOLVED) {
    return { grid: inst.grid, solved: true, nodes: inst.nodes, lineSolves };
  }
  return { grid: fallback, solved: false, nodes: inst.nodes, lineSolves };
}

// ---------------------------------------------------------------------------
// Entry point.
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  let text: string;
  try {
    text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  } catch {
    continue; // not an instance directory; never let one stray entry kill the run
  }
  const puzzle = parsePuzzle(text);
  const { grid, solved, nodes, lineSolves } = solveInstance(puzzle);
  if (DEBUG) {
    console.error(`${id} ${puzzle.w}x${puzzle.h} solved=${solved} nodes=${nodes} lineSolves=${lineSolves}`);
  }
  const lines: string[] = [];
  for (let y = 0; y < puzzle.h; y++) {
    let s = '';
    for (let x = 0; x < puzzle.w; x++) s += grid[y * puzzle.w + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
if (DEBUG) {
  console.error(`total nodes=${budget.nodes} lineSolves=${budget.lineSolves} exhausted=${budget.exhausted}`);
}
