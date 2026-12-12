#!/usr/bin/env node
"use strict";
// No dependencies. Vertices 0..15 encode the nonzero residues 1..16 of Z/17.
// Enumerate all 8+8 cuts, all rainbow perfect matchings, and the few
// potential exceptions to the 12/7 triples-per-pair bound.

const pop = new Uint8Array(1 << 16);
for (let m = 1; m < pop.length; ++m) pop[m] = pop[m >> 1] + (m & 1);
const assert = (ok, msg) => { if (!ok) throw Error(msg); };

const starters = [];
function enumerate(remaining, distances, edgeMasks, edges) {
  if (!remaining) {
    starters.push([edgeMasks, edges]);
    return;
  }
  const least = remaining & -remaining, x = 31 - Math.clz32(least);
  remaining ^= least;
  for (let tail = remaining; tail; tail &= tail - 1) {
    const bit = tail & -tail, y = 31 - Math.clz32(bit);
    const d = 1 << Math.min(y - x, 17 - y + x);
    if ((distances & d) === 0)
      enumerate(remaining ^ bit, distances | d,
                [...edgeMasks, least | bit], edges | (1n << BigInt(x * 16 + y)));
  }
}

function pack(rows, n) {
  if (!n) return true;
  for (let i = 0; i <= rows.length - n; ++i) {
    const row = rows[i];
    if (pack(rows.slice(i + 1).filter(other => !(other & row)), n - 1)) return true;
  }
  return false;
}

function pools(cut) {
  const internal = [], crossing = [];
  for (const [edgeMasks, edges] of starters) {
    if (edgeMasks.every(e => pop[e & cut] === 1)) crossing.push(edges);
    if (edgeMasks.every(e => pop[e & cut] !== 1)) internal.push(edges);
  }
  return [crossing, internal];
}

// When a,b are crossing/internal starter caps, a mixed pair has degree
// at most a-1 and a crossing-crossing pair has degree at most b.
// 1 / (2/(a-1) + 1/b) > 12/7 iff the integer inequality below holds.
const violates = (a, b) => a > 1 && b > 0 && 7 * (a - 1) * b > 12 * (2 * b + a - 1);

enumerate(65535, 0, [], 0n);
assert(starters.length === 3857, "starter total");
let residues = 0;
for (let x = 1; x <= 16; ++x) residues |= 1 << ((x * x) % 17 - 1);
const summary = { starters: starters.length, cuts: 0, quadraticCuts: 0, packingChecks: 0 };

for (let cut = 0; cut <= 65535; ++cut) {
  if (pop[cut] !== 8) continue;
  ++summary.cuts;
  const c = Array(8).fill(0);
  for (let x = 0; x < 16; ++x)
    for (let y = x + 1; y < 16; ++y)
      if (((cut >> x) ^ (cut >> y)) & 1) ++c[Math.min(y - x, 17 - y + x) - 1];
  // Exactly 15 edges per difference after deleting vertex 0 of Z/17.
  // Each starter takes one edge per difference.
  let a = Math.min(...c), b = 15 - Math.max(...c);

  if (cut === residues || cut === (65535 ^ residues)) {
    assert(a === 8 && b === 7, "quadratic cut counts");
    const [, internal] = pools(cut);
    assert(internal.length === 33 && pack(internal, 4) && !pack(internal, 5),
           "maximum quadratic internal packing is four");
    ++summary.quadraticCuts;
    continue;
  }
  if (!violates(a, b)) continue;
  ++summary.packingChecks;
  const [crossing, internal] = pools(cut);
  while (violates(a, b)) {
    if (!pack(crossing, a)) --a;
    else if (!pack(internal, b)) --b;
    else throw Error("unresolved cut " + cut + ": " + a + "," + b);
  }
}

assert(summary.cuts === 12870 && summary.quadraticCuts === 2 &&
       summary.packingChecks === 992, "expected counts");
console.log(JSON.stringify(summary));
console.log("At most 189 deficient links; at least 266 rank-19 links.");
