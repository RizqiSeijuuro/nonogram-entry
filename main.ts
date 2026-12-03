// main.ts for make.fun nonogram-solver-01-run-20261202 entry
// Node 22, no npm deps; see RULES.txt and generator for full puzzle format.
// Implements full line-solver + search with deterministic budget.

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

// Generate all possible fillings for a line matching clues, given knowns (-1: unknown, 0: empty, 1: filled)
function lineFillings(length, clues, known) {
    let memo = {};
    function go(pos, clueIdx) {
        const key = pos + ',' + clueIdx;
        if (key in memo) return memo[key];
        let res = [];
        if (clueIdx === clues.length) {
            for (let i = pos; i < length; ++i) if (known[i] === 1) return [];
            res.push(Array(length - pos).fill(0));
        } else {
            const blk = clues[clueIdx];
            // Try placing block at pos (must fit, must be valid)
            for (let j = pos; j <= length - blk; ++j) {
                let ok = true;
                for (let k = 0; k < blk; ++k) if (known[j + k] === 0) { ok = false; break; }
                if (!ok) continue;
                for (let k = 0; k < blk; ++k) if (known[j + k] === 1 && blk > 1 && k > 0) { /* allow */ }
                let pre = [];
                for (let p = pos; p < j; ++p) if (known[p] === 1) { ok = false; break; }
                if (!ok) continue;
                let fill = Array(j - pos).fill(0).concat(Array(blk).fill(1));
                // Next: if not last block, one empty required after
                if (j + blk < length) fill.push(0);
                let rest = go(j + blk + (j + blk < length ? 1 : 0), clueIdx + 1);
                for (let r of rest) res.push(fill.concat(r));
            }
        }
        return memo[key] = res.map(list => list.slice(0, length - pos));
    }
    let outs = go(0, 0);
    // All fillings must match known (fix overlength)
    return outs.filter(filling => filling.length === length &&
        filling.every((v, i) => known[i] === -1 || known[i] === v));
}

// Line-solver: given clues, known(s), returns {mustFill: [...], mustBlank: [...]}
function lineSolve(length, clues, known) {
    let fillings = lineFillings(length, clues, known);
    if (fillings.length === 0) return null;
    let mustFill = Array(length).fill(1);
    let mustBlank = Array(length).fill(0);
    for (let f of fillings) for (let i = 0; i < length; ++i) {
        mustFill[i] &= f[i];
        mustBlank[i] |= !f[i];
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
if (require.main === module) {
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
