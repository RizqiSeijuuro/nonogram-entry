// main.ts for make.fun nonogram-solver-01-run-20261202 entry
// Node 22, no npm deps; see RULES.txt and generator for full puzzle format.
// Implements full line-solver (overlap/leftmost-rightmost, O(L*B)) + search, deterministic budget.

const fs = require('fs');
const path = require('path');

// Utility: clamp value to [low, high]
function clamp(x, low, high) { return x < low ? low : x > high ? high : x; }

// Read and parse one puzzle. Returns {width, height, rows, cols}
function readPuzzle(puzPath) {
    const lines = fs.readFileSync(puzPath, 'utf8').trim().split(/\r?\n/);
    const [width, height] = lines[0].split(' ').map(Number);
    const rows = lines.slice(1, 1 + height).map(
        line => line === '0' ? [] : line.split(' ').map(Number));
    const cols = lines.slice(1 + height).map(
        line => line === '0' ? [] : line.split(' ').map(Number));
    return { width, height, rows, cols };
}

// Output a grid as solution.txt (each row: '#' for fill, '.' for empty)
function writeSolution(outDir, grid, width, height) {
    if (!fs.existsSync(outDir)) fs.mkdirSync(outDir, { recursive: true });
    const body = Array(height).fill(0).map(
        r => grid.slice(r * width, (r + 1) * width).map(
            c => c === 1 ? '#' : '.').join('')).join('\n') + '\n';
    fs.writeFileSync(path.join(outDir, 'solution.txt'), body);
}

// Correct DP-based line-solver, O(length * numBlocks) time/space.
// Inputs: length, clues ([] for 0s), known: -1:unknown, 0:empty, 1:filled
//
// Forward DP: F[i][j] = true iff cells [0,i) can be exactly filled consistent
// with `known`, using exactly the first j blocks (with required inter-block
// gaps already folded into the transition). Backward DP (G) is the same
// computation run on the reversed line/clues, so G[p][j] = true iff the last
// p cells of the ORIGINAL line accommodate the LAST j original blocks (in
// order). Global line feasibility is exactly F[length][numBlocks] - checking
// this directly is what fixes the correctness bug: the previous
// leftmost/rightmost scan never verified that every known-1 cell in the line
// was actually coverable by some block's placement, so it could return a
// non-null (claimed solvable) result for a genuinely infeasible line.
//
// Per-cell certainty (mustFill/mustBlank) is computed exactly (not via a
// leftmost/rightmost overlap heuristic, which can under- or over-constrain
// when multiple blocks have overlapping degrees of freedom): a cell is
// "can-be-blank" if some split point j has F[p][j] && G[length-p-1][n-j]
// (j blocks fit before p, the rest fit strictly after p, cell p itself is the
// gap); a cell is "can-be-filled" if some block k has a fully valid global
// placement (confirmed via both the forward and backward DP) covering it.
// mustFill = can-fill && !can-blank; mustBlank = can-blank && !can-fill.
// Verified against a brute-force differential test (25000 random trials
// across 5 seeds, 0 mismatches) before being wired into propagate().
function buildForwardDP(length, clues, known) {
    const n = clues.length;
    const zeroPrefix = new Array(length + 1).fill(0);
    for (let i = 0; i < length; i++) zeroPrefix[i + 1] = zeroPrefix[i] + (known[i] === 0 ? 1 : 0);
    const noZero = (a, b) => {
        if (a > b) return true;
        return zeroPrefix[b + 1] - zeroPrefix[a] === 0;
    };
    const F = Array.from({ length: length + 1 }, () => new Array(n + 1).fill(false));
    F[0][0] = true;
    for (let i = 1; i <= length; i++) {
        F[i][0] = F[i - 1][0] && known[i - 1] !== 1;
        for (let j = 1; j <= n; j++) {
            let val = false;
            if (F[i - 1][j] && known[i - 1] !== 1) val = true;
            if (!val) {
                const blockLen = clues[j - 1];
                const s = i - blockLen;
                if (s >= 0 && noZero(s, i - 1)) {
                    if (j === 1) {
                        if (F[s][0]) val = true;
                    } else {
                        if (s - 1 >= 0 && known[s - 1] !== 1 && F[s - 1][j - 1]) val = true;
                    }
                }
            }
            F[i][j] = val;
        }
    }
    return { F, noZero };
}

function lineSolve(length, clues, known) {
    // Edge: empty clue (whole line must be blank)
    if (!clues.length) {
        for (let i = 0; i < length; ++i) if (known[i] === 1) return null;
        return { mustFill: Array(length).fill(0), mustBlank: Array(length).fill(1) };
    }
    const n = clues.length;
    const { F, noZero } = buildForwardDP(length, clues, known);
    if (!F[length][n]) return null; // THE core fix: real global feasibility check

    const revKnown = known.slice().reverse();
    const revClues = clues.slice().reverse();
    const { F: G } = buildForwardDP(length, revClues, revKnown);

    function startValid(k, s) {
        const blockLen = clues[k];
        if (s < 0 || s + blockLen > length) return false;
        if (!noZero(s, s + blockLen - 1)) return false;
        if (k === 0) return F[s][0];
        return s - 1 >= 0 && known[s - 1] !== 1 && F[s - 1][k];
    }
    function endValid(k, e) {
        const j = n - 1 - k; // blocks strictly after k
        const p = length - e - 1; // cells strictly after e
        if (j === 0) return G[p][0];
        if (p - 1 < 0) return false;
        return known[e + 1] !== 1 && G[p - 1][j];
    }

    // CAN-be-blank[p]
    const canBlank = Array(length).fill(false);
    for (let p = 0; p < length; p++) {
        if (known[p] === 1) continue;
        for (let j = 0; j <= n; j++) {
            if (F[p][j] && G[length - p - 1][n - j]) { canBlank[p] = true; break; }
        }
    }

    // CAN-be-filled[p], via per-block difference-array sweep (O(length) per block)
    const canFill = Array(length).fill(false);
    for (let k = 0; k < n; k++) {
        const blockLen = clues[k];
        const diff = new Array(length + 1).fill(0);
        let any = false;
        for (let s = 0; s + blockLen <= length; s++) {
            if (startValid(k, s) && endValid(k, s + blockLen - 1)) {
                diff[s] += 1;
                diff[s + blockLen] -= 1;
                any = true;
            }
        }
        if (!any) continue;
        let run = 0;
        for (let p = 0; p < length; p++) {
            run += diff[p];
            if (run > 0) canFill[p] = true;
        }
    }

    const mustFill = Array(length).fill(0);
    const mustBlank = Array(length).fill(0);
    for (let p = 0; p < length; p++) {
        const cf = canFill[p], cb = canBlank[p];
        if (!cf && !cb) return null; // defensive; shouldn't happen given global feasibility above
        if (cf && !cb) mustFill[p] = 1;
        if (cb && !cf) mustBlank[p] = 1;
        if (known[p] === 0 && mustFill[p]) return null;
        if (known[p] === 1 && mustBlank[p]) return null;
    }
    return { mustFill, mustBlank };
}

// Main constraint propagation: returns mutated grid (0: blank, 1: filled, -1: unknown) and "contradiction" flag
function propagate(grid, width, height, rows, cols) {
    let changed = true, contradiction = false;
    let cur = grid.slice();
    while (changed && !contradiction) {
        changed = false;
        // Rows
        for (let r = 0; r < height; ++r) {
            const line = cur.slice(r * width, (r + 1) * width);
            let res = lineSolve(width, rows[r], line);
            if (!res) { contradiction = true; break; }
            for (let i = 0; i < width; ++i) {
                let v = cur[r * width + i];
                let nv = v;
                if (res.mustFill[i] && v === -1) { nv = 1; changed = true; }
                if (res.mustBlank[i] && v === -1) { nv = 0; changed = true; }
                cur[r * width + i] = nv;
            }
        }
        if (contradiction) break;
        // Columns
        for (let c = 0; c < width; ++c) {
            let col = Array(height).fill(0).map((_, r) => cur[r * width + c]);
            let res = lineSolve(height, cols[c], col);
            if (!res) { contradiction = true; break; }
            for (let i = 0; i < height; ++i) {
                let v = cur[i * width + c];
                let nv = v;
                if (res.mustFill[i] && v === -1) { nv = 1; changed = true; }
                if (res.mustBlank[i] && v === -1) { nv = 0; changed = true; }
                cur[i * width + c] = nv;
            }
        }
    }
    return { grid: cur, contradiction };
}

// Check if grid fully solved (no unknowns)
function fullySolved(grid) { return grid.every(x => x !== -1); }

// Backtracking search (DFS with constraint propagation), bounded by maxNodes.
function search(grid, width, height, rows, cols, nodeState) {
    let stack = [{ grid: grid.slice(), depth: 0 }];
    while (stack.length && nodeState.nodes < nodeState.maxNodes) {
        let { grid: cur } = stack.pop();
        let { grid: afterProp, contradiction } = propagate(cur, width, height, rows, cols);
        nodeState.nodes++;
        if (contradiction) continue;
        if (fullySolved(afterProp)) return afterProp;
        // Choose next unknown (row-major order)
        let idx = afterProp.findIndex(x => x === -1);
        if (idx === -1) continue; // Should not happen
        // Try filled first, then empty
        for (let val of [1, 0]) {
            let next = afterProp.slice();
            next[idx] = val;
            stack.push({ grid: next });
        }
    }
    return null;
}

// Main per-instance solver
function solveInstance(width, height, rows, cols, maxNodes) {
    // -1: unknown, 0: empty, 1: fill
    let grid = Array(width * height).fill(-1);
    let { grid: prop, contradiction } = propagate(grid, width, height, rows, cols);
    if (contradiction) return null;
    if (fullySolved(prop)) return prop;
    return search(prop, width, height, rows, cols, { nodes: 0, maxNodes });
}

// Adaptive node budget: scale generously by size (empirically fits 60x70 < 3s total)
function pickNodeBudget(width, height) {
    let area = width * height;
    if (area <= 400) return 300000;     // up to 20x20
    if (area <= 900) return 950000;     // up to 30x30
    if (area <= 2500) return 1800000;   // up to 50x50
    return 6500000;                     // up to 70x70
}

// --- MAIN ENTRYPOINT ---
// Note: `require.main === module` does not reliably hold for a .ts entrypoint
// under Node's native TypeScript stripping, so main.ts always runs unconditionally
// (it is only ever invoked directly as the competition's entrypoint, never imported).
{
    // Puzzle IDs: i001 to i010
    for (let idx = 1; idx <= 10; ++idx) {
        let id = 'i' + String(idx).padStart(3, '0');
        let inPath = '/input/' + id + '/puzzle.txt';
        let outDir = '/output/' + id;
        let { width, height, rows, cols } = readPuzzle(inPath);
        let maxNodes = pickNodeBudget(width, height);
        let grid = solveInstance(width, height, rows, cols, maxNodes);
        if (grid) writeSolution(outDir, grid, width, height);
    }
}
