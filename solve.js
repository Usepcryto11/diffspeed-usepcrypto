// diffspeed: a faster drop-in for makefun-diff 1.0.0, written from the rule in the house
// baseline's vendor/makefun-diff/index.js header. It returns exactly makefun-diff's patch
// for every { old, new }, but its Myers search keeps no path objects: it stores the
// furthest-reaching x of every (d, k) in flat Int32Array rows and backtracks the first
// path to reach both ends, with the same tie-break (a deletion wins when both a deletion
// and an insertion reach the same point) and no edge pruning. Lines are interned to small
// integer ids once, so every line comparison in the search is an integer comparison.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** Intern one line string to its id, adding it to the table when new. */
function intern(map, uniq, line) {
  let id = map.get(line);
  if (id === undefined) {
    id = uniq.length;
    map.set(line, id);
    uniq.push(line);
  }
  return id;
}

/**
 * A text's lines as integer ids. A text is cut after every '\n', the only separator (a
 * '\r' is part of its line); a last line with no '\n' is a line too. Two lines are equal
 * only when they are the same code units, newline or its absence included, which the
 * interned strings carry exactly.
 */
function tokenizeIds(text, map, uniq) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const count = last + (parts[last] !== '' ? 1 : 0);
  const ids = new Int32Array(count);
  for (let i = 0; i < last; i++) ids[i] = intern(map, uniq, parts[i] + '\n');
  if (parts[last] !== '') ids[last] = intern(map, uniq, parts[last]);
  return ids;
}

/**
 * The runs of the edit script of the middle lines a into b, [{ kind, count }] in order,
 * by the header's rule: Myers's greedy search from the first lines, keeping on each
 * diagonal the path reaching furthest into the old text, the deletion's path when a
 * deletion and an insertion reach the same point, never moving past either text's end,
 * pruning no edge diagonal, and following every run of lines equal in both as far as it
 * goes; the first path to reach both ends is the script.
 *
 * Forward pass: rows[d] is an Int32Array of length 2d+1 holding, at index k+d, the
 * furthest old-line count reached on diagonal k after d edits and its snake, or -1 when
 * that diagonal is unreachable at that depth. Backtrack: the choice at each step is
 * replayed with the same guards and tie-break, the snake before it counted as kept
 * lines, so the runs are the first path's runs exactly.
 */
function myersRuns(a, b) {
  const n = a.length;
  const m = b.length;
  const rows = [];
  // d = 0: the initial snake from the first lines.
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) { x++; y++; }
  const row0 = new Int32Array(1);
  row0[0] = x;
  rows[0] = row0;
  if (x === n && y === m) return [];
  let D = -1;
  let kFinal = 0;
  const kEnd = n - m;
  outer: for (let d = 1; d <= n + m; d++) {
    const row = new Int32Array(2 * d + 1);
    rows[d] = row;
    const prev = rows[d - 1];
    // j = k + d, 0..2d step 2; the deletion reads prev[j - 2], the insertion prev[j],
    // so the insertion value of this step is the deletion value of the next: carry it.
    let carry = -1;
    for (let j = 0; j <= 2 * d; j += 2) {
      const k = j - d;
      let hasDel = false;
      let hasIns = false;
      let delScore = 0;
      let insScore = 0;
      let xDel = 0;
      let xIns = 0;
      if (j > 0) {
        const xp = carry;
        if (xp >= 0 && xp < n) { hasDel = true; delScore = xp; xDel = xp + 1; }
      }
      if (j < 2 * d) {
        const xp = prev[j];
        if (xp >= 0 && xp - k <= m) { hasIns = true; insScore = xp - 1; xIns = xp; }
        carry = xp;
      }
      if (!hasDel && !hasIns) { row[j] = -1; continue; }
      let xx = (!hasIns || (hasDel && delScore >= insScore)) ? xDel : xIns;
      const lim = n < m + k ? n : m + k;
      while (xx < lim && a[xx] === b[xx - k]) xx++;
      row[j] = xx;
      if (xx === n && k === kEnd) { D = d; kFinal = k; break outer; }
    }
  }
  if (D < 0) throw new Error('diffspeed: the search ended without reaching both ends');
  // Backtrack from (D, kFinal): per depth, the snake before the edit step, then the edit.
  const rev = [];
  const push = (kind, count) => {
    if (count <= 0) return;
    const last = rev[rev.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else rev.push({ kind, count });
  };
  let cx = n;
  let cy = m;
  let k = kFinal;
  for (let d = D; d >= 1; d--) {
    const prev = rows[d - 1];
    let hasDel = false;
    let hasIns = false;
    let delScore = 0;
    let insScore = 0;
    if (k > -d) {
      const xp = prev[k + d - 2];
      if (xp >= 0 && xp < n) { hasDel = true; delScore = xp; }
    }
    if (k < d) {
      const xp = prev[k + d];
      if (xp >= 0 && xp - k <= m) { hasIns = true; insScore = xp - 1; }
    }
    const isDel = !hasIns || (hasDel && delScore >= insScore);
    const xPre = isDel ? prev[k + d - 2] + 1 : prev[k + d];
    const yPre = xPre - k;
    push(KEEP, cx - xPre);
    if (isDel) {
      push(DELETE, 1);
      cx = xPre - 1;
      cy = yPre;
      k = k - 1;
    } else {
      push(INSERT, 1);
      cx = xPre;
      cy = yPre - 1;
      k = k + 1;
    }
  }
  push(KEEP, cx);
  rev.reverse();
  return rev;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? `${op}${line}` : `${op}${line}\n%\n`;
}

/** make.fun's own patch of input.old into input.new, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('diffspeed: the input is { old, new }, two strings');
  }
  const map = new Map();
  const uniq = [];
  const a = tokenizeIds(input.old, map, uniq);
  const b = tokenizeIds(input.new, map, uniq);
  const n = a.length;
  const m = b.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...myersRuns(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix)));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * 3 kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * 3) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', uniq[a[at]]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', uniq[a[c.o + i]]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', uniq[b[c.p + i]]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', uniq[a[at]]));
  }
  return out.join('');
}
