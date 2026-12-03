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

// Fast line-solver: leftmost/rightmost block placement (classic overlap algo)
// Inputs: length, clues ([] for 0s), known: -1:unknown, 0:empty, 1:filled
function lineSolve(length, clues, known) {
    // Edge: empty clue
    if (!clues.length) {
        let mustBlank = Array(length).fill(1);
        for (let i = 0; i < length; ++i) if (known[i] === 1) return null;
        return { mustFill: Array(length).fill(0), mustBlank };
    }
    let n = clues.length;
    // Step 1: compute leftmost positions (inclusive, where block can start)
    let left = Array(n);
    let pos = 0;
    for (let i = 0; i < n; ++i) {
        while (true) {
            // All cells for this block must not be 0
            let valid = true;
            if (pos + clues[i] > length) return null;
            for (let k = 0; k < clues[i]; ++k) if (known[pos + k] === 0) { valid = false; break; }
            // Next spot after must be 0 unless last block
            if (valid && i < n-1 && known[pos + clues[i]] === 1) valid = false;
            if (valid) break;
            pos++;
        }
        left[i] = pos;
        // Next: skip over current (must be past block and one zero blank)
        pos += clues[i];
        if (i < n-1) pos++;
    }
    // Step 2: compute rightmost positions (inclusive, where block can start)
    let right = Array(n);
    pos = length;
    for (let i = n - 1; i >= 0; --i) {
        pos -= clues[i];
        let start = pos;
        while (true) {
            let valid = true;
            if (start < 0) return null;
            for (let k = 0; k < clues[i]; ++k) if (known[start + k] === 0) { valid = false; break; }
            if (valid && i > 0 && known[start - 1] === 1) valid = false;
            if (valid) break;
            start--;
        }
        right[i] = start;
        pos = start;
        if (i > 0) pos--;
    }
    // Step 3: must-fill/must-blank masks
    let mustFill = Array(length).fill(0);
    let mustBlank = Array(length).fill(0);
    // For each block, mark overlap of left[i]..left[i]+clues[i]-1 and right[i]..right[i]+clues[i]-1
    let used = Array(length).fill(0);
    for (let i = 0; i < n; ++i) {
        let lo = left[i], hi = right[i];
        let block = clues[i];
        for (let j = 0; j < block; ++j) {
            for (let p = clamp(lo+j, hi+j, hi+j); p <= clamp(hi+j, lo+j, lo+j); p++) {
                // Actually, since lo <= hi always (left..right) we only care about any j that is covered by both
                // Overlap is [max(left[i], right[i]), min(left[i]+clues[i]-1, right[i]+clues[i]-1)]
                // So cells for block i in [left[i],left[i]+block-1] and [right[i],right[i]+block-1]
                // The overlap is [Math.max(left[i], right[i]), Math.min(left[i]+block-1, right[i]+block-1)]
                break;
            }
        }
        let o_start = Math.max(left[i], right[i]);
        let o_end = Math.min(left[i] + block - 1, right[i] + block - 1);
        for (let j = o_start; j <= o_end; ++j) mustFill[j] = 1;
        for (let j = left[i]; j < left[i] + block; ++j) used[j] = 1;
        for (let j = right[i]; j < right[i] + block; ++j) used[j] = 1;
    }
    // Anything not used by any block and not forced known==1 must be blank
    for (let i = 0; i < length; ++i) {
        if (!used[i] && (known[i] !== 1)) mustBlank[i] = 1;
        // If known filled in a must-blank: contradiction
        if (mustBlank[i] && known[i] === 1) return null;
        // If known blank in a must-fill: contradiction
        if (mustFill[i] && known[i] === 0) return null;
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
