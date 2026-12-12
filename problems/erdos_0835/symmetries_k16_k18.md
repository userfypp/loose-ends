# Erdős #835: symmetries at k = 16 and k = 18 (9 December 2026)

Labels: **Proved** (complete proof here or by cited repository results), **Computed** (script, command,
output), **Speculation**. Scripts are in `scripts/` with the prefix `sym_` (compile `xc` first: `cc -O2 -o xc xc.c`).

## 0. Summary

| # | Statement | Status | New w.r.t. repo (HEAD f7b7d70) |
|---|---|---|---|
| A | k ≡ 0 (mod 4): no involutory symmetry fixes exactly two points; so G has odd order | Proved | No: rederived independently; meanwhile committed as `involution_two_fixed.md` (376018b, f7b7d70) |
| C | k = 18: no involutory symmetry at all; G has odd order and embeds in Sym(19) | Proved | Yes (research_notes §11 lists colour-fixing involutions as open) |
| D | k = 18: no symmetry of order 3 with twelve 3-cycles and 7 fixed colours | Proved (uses ¬P(6), Kramer–Mesner; also Computed) | Yes |
| E | k = 16: G ∈ {1, Z3, Z5, Z7, Z15, Z7⋊Z3, Z17} | Proved (A + repo results) | Refines "|G| divides 105" |
| F | k = 18: element orders ⊆ {1,3,5,7,9,11,17,19,35} | Computed (C + repo enumeration) | Yes |
| G | Frobenius Z19⋊Z3 at k = 18: invariant-starter reduction, 531 base cases, ≈10^15 nodes | Computed + Speculation (estimate) | Yes (numbers) |

Negative results (§6): per-colour congruences on invariant unions are satisfiable for the order-3, 5, 7
types at k = 16 (also with Z15-invariance); undecided for (3,12,0,f=4) at k = 18; type LPs with the
complement trick are feasible for elements of order 4 and 6 at k = 18 (now moot by C).

## 1. Prime-order types still admissible

Notation (q, m, e, a, f): order, q-cycles, fixed points, colour q-cycles, fixed colours.

k = 16 (Corollary 6.2, Corollary 15.3, Theorem A): (3,10,2,5,2), (5,6,2,3,2), (7,4,4,2,3), (17,1,15,1,0).
No involution remains (A removes (2,15,2,8,1); 15.3 removed the fixed-point-free ones).

k = 18 (`types18'` of `lean/types.lean`, Theorem 15.2, Theorems C and D): (3,11,3,6,1), (3,12,0,5,4),
(3,12,0,6,1), (5,7,1,a,19−5a) for a = 1,2,3, (7,5,1,a,19−7a) for a = 1,2, (11,3,3,1,8), (17,2,2,1,2),
(19,1,17,1,0). Removed here: the involution (2,18,0,0,19) by C, and (3,12,0,4,7) by D.

## 2. Theorem A (k ≡ 0 mod 4) — Proved, not new

σ an involutory symmetry with fixed points x, y; τ = σ∘(x y). For a τ-transversal A = T ∪ {x}:
A^c = σT ∪ {y} has colour c(A) (complement symmetry), σA = σT ∪ {x} has colour γ(c(A)), and these two
sets share k−1 points, so γ moves c(A). Unions of k/2 τ-pairs are σ-invariant, so their colours are
fixed. For a fixed colour i, Proposition 12.3 with T_i = 0 gives I_i = −(2^k − C(k,k/2))/(k+1) < 0.
At k = 16: I_i = −3098. Check: `python3 sym_involution_k0mod4.py` (k = 2: all 6 involutions with two fixed
points satisfy every step and T + I = 2; S(3,4,8): T − I = 2 on all 105 matchings; arithmetic for
k ≤ 400) → `all checks passed`. The repository now contains the same theorem with Lean proofs
(`lean/two_fixed.lean`); I found it before seeing that commit, so it is only a confirmation.

## 3. Theorem C: no involutory symmetry at k = 18 — Proved

**Theorem C.** A coloring with P(18) has no symmetry (σ, γ) with σ an involution. Hence its symmetry
group G has odd order, the colour action φ is injective (G ↪ Sym(19)), and G is solvable (Feit–Thompson).

*Proof.* By Corollary 15.4(1) (Lean: `involution_fpf_all`, `fpf_involution_fixes_colors`) σ is
fixed-point-free with transpositions P_1, …, P_18 and γ = id. So every class C_i is σ-invariant, and the
proof of Theorem 6.1(3) applies to C_i alone: for a σ-invariant set T of size s ≤ 17, the number of
σ-invariant blocks of colour i containing T is ≡ λ_s (mod 2) (the other blocks through T come in pairs
{B, σB}). Here λ_14 = C(22,4)/19 = 385 (odd) and λ_16 = C(20,2)/19 = 10 (even).

Fix a union J of 7 transpositions and let R be the other 11. The σ-invariant 18-sets containing J are
J ∪ P_v ∪ P_w, {v, w} ⊂ R: the 55 edges of K_R. Colour edge vw by c(J ∪ P_v ∪ P_w), and let E_i be the
edges of colour i.
- T = J ∪ P_v (s = 16): its σ-invariant supersets are the 10 edges at v, so every E_i has even degree at
  every vertex.
- T = J (s = 14): |E_i| is odd for every colour i (all 19 colours are fixed).
An edge set with all degrees even has |E_i| ≠ 1, so |E_i| ≥ 3, and 55 = Σ_i |E_i| ≥ 19·3 = 57. ∎

The kernel of φ is a 2-group (Section 15), hence trivial. With Proposition 11.1(2): if 19 divides |G|,
G is Z19 or Z19⋊Z3 (unchanged). The argument is the "two-level" version of Proposition 2 (which is the
one-level window: T = 8 transpositions). Lean outline: `invariant_blocks_modEq` (per colour) for the two
sets T, then a finite lemma "odd edge set with even degrees has ≥ 3 edges" (|E| = 1 gives a vertex of
degree 1).

*Checks* (Computed): `python3 sym_k18_involution.py` prints
```
k=18: lambda_14 = 385 lambda_16 = 10 ; 19*3 = 57 > C(11,2) = 55
S(3,4,8): fpf involutory automorphisms checked: 49
S(5,6,12): fpf involutory automorphisms checked: 396
k = 2 mod 4, k+1 prime, k <= 200, windows r <= 3 that exclude a colour-fixing involution: [(10, 2, 3, 21), (18, 2, 3, 55)]
all checks passed
```
On every fixed-point-free involutory automorphism of S(3,4,8) and S(5,6,12) it checks the single-design
congruences for all invariant T and the predicted degree/edge parities of every window graph. The scan
(minimal weight of a 0/1 solution of the window congruences, by MILP, for windows of 1–3 transpositions)
excludes only k = 10 (known) and k = 18 among k ≡ 2 (mod 4), k+1 prime, k ≤ 200: for larger k the window
has too many sets, so the argument is specific to k = 18.

## 4. Proposition D: (3,12,0,a=4,f=7) at k = 18 — Proved

**Proposition D.** Let g be a fixed-point-free symmetry of prime order q, q | k, with m = 2k/q cycles,
and h = k/q. If λ_{k−q} ≡ 1 (mod q) and γ fixes exactly f = h+1 colours, then S ↦ c(⋃S) (S an h-set of
cycles) is a colouring of the h-subsets of the m = 2h cycles with h+1 colours that has P(h).

*Proof.* For an (h−1)-set J of cycles (|⋃J| = k−q ≤ k−1), the g-invariant k-sets containing ⋃J are the
h+1 sets ⋃J ∪ C. Their colours are γ-fixed, and by Theorem 6.1(3) per colour each of the f = h+1 fixed
colours occurs ≡ 1 (mod q) times, so at least once, hence exactly once. So the h+1 extensions of every
(h−1)-set of cycles have distinct colours, which is P(h) (as in the README's first paragraph). ∎

At k = 18, q = 3: h = 6, λ_15 = C(21,3)/19 = 70 ≡ 1 (mod 3), and the type (3,12,0,4,7) has f = 7. P(6)
fails: deriving at a 2-set gives a large set of SQS(10), and at most 5 pairwise disjoint SQS(10) exist
(Kramer–Mesner 1974, as cited in `literature_and_barriers.md`). Computed independently:
`python3 sym_lsqs10.py` → 2520 labelled SQS(10), `count 0 nodes 9001` large sets; controls LSTS(7): 30 systems,
`count 0` (Cayley); LSTS(9): 840 systems, `count 15360`. This removes no element order (an element of
order 9 has a cube of type (3,12,0,·,·) with f ∈ {1, 4} available).

`python3 -B sym_cycle_coloring_scan.py` (all candidates 16 ≤ k ≤ 200, fixed-point-free odd types passing
Theorem 6.1) finds the same situation at k = 36 (P(12)), 72 (P(24)), 100 (P(20)), 162 (P(54)) (excluded,
P(12) via S(4,5,17)), and P(36), P(42), P(30), P(60), P(28), P(66) at k = 108, 126, 150, 180, 196, 198
(conditional). No type has an impossible split.

## 5. Group consequences

**E (k = 16), Proved.** By A, G has odd order, element orders in {1,3,5,7,15,17} (Section 15's list
without even orders). If 17 | |G|, G = Z17 (Corollary 6.3(4) with A). Otherwise |G| divides 105
(Corollary 6.3(3)); order 35 forces Z35 and order 105 forces a normal Sylow 5 or 7 (Sylow counts
1/21 and 1/15: 84 + 90 > 104) and so a cyclic subgroup of order 35: both need an element of order 35.
Order 21 without an element of order 21 is Z7⋊Z3. So G ∈ {1, Z3, Z5, Z7, Z15, Z7⋊Z3, Z17}.
In Z7⋊Z3 the order-3 element u fixes one 7-cycle C0 of g (one fixed point there) and one point w0 of
Fix(g), 3-cycles the other three 7-cycles and Fix(g)∖{w0}, and 3-cycles the three g-fixed colours; the
P(2)-structure of Section 14 on Fix(g) then gives a Latin square L(j, m) = γ_u^j L(0, m−j) that exists
(s(x) = −x + c). No contradiction found (Speculation: it survives these counts).

**F (k = 18), Computed.** `python3 -B sym_k18_orders.py` (reuses `element_orders` of `k18_symmetry.py`):
```
repo element orders: [2, 3, 4, 5, 6, 7, 9, 11, 12, 17, 18, 19, 34, 35, 36]
without involutions (Theorem C): [3, 5, 7, 9, 11, 17, 19, 35]
and without (3,12,0,4,7) (Proposition D): [3, 5, 7, 9, 11, 17, 19, 35]
```
with point types 3: {3^12, 1^3 3^11}, 5: 1 5^7, 7: 1 7^5, 9: 9^4, 11: 1^3 11^3, 17: 1^2 17^2,
19: 1^17 19, 35: 1 35. Burnside on the 36 points excludes Z5×Z5 ((36+24)/25) and Z7×Z7 ((36+48)/49).

## 6. Obstructions tried that give nothing (Computed)

- *Per-colour congruences on invariant unions, k = 16* (`sym_union_colors.py`, `sym_union_colors_sym.py`). For
  (3,10,2,5,2): χ(I) = [c(I ∪ x) = α] on 5-sets of the 10 cycles, χ(I^c) = 1 − χ(I) (complement),
  Σ_{I⊇J} χ ≡ λ_{3|J|+1} (residues 0,0,1,0,0 for |J| = 0..4): HiGHS finds a solution (verified), also
  when χ is invariant under the order-15 action (two 5-cycles on the cycles). (5,6,2,3,2): forces a
  2-(6,3,2) design with no complementary blocks; exists, also Z3-invariant. (7,4,4,2,3): forces a Latin
  square (each colour on one complementary pair of 2-unions per matching of Fix); exists.
- *(3,12,0,5,4) at k = 18* (`sym_union_colors_fpf.py 3 12 18 4`): 924 unions × 4 colours, complement and all
  per-colour congruences (residues 0,0,0,0,1,1): HiGHS hit its 900 s limit, undecided. The top levels
  force at each 5-set of cycles the colour pattern (1,1,1,4) and imply the level-4 congruence; levels
  0–3 are independent.
- *Complement trick for odd orders.* |gA △ A^c| ≥ e + m for g of odd order (each fixed point and each
  odd cycle contributes), so gA and A^c are never adjacent: Lemma-A-type arguments need even cycles.
- *Even orders at k = 18 (now moot).* For h with all cycles of even length ≥ 4, a set alternating on all
  cycles but one, and with two adjacent points on the last, has |hA ∩ A^c| = k−1, so γ_h moves its colour:
  no colour-fixing element of order 4 (this gave "ker φ elementary abelian" before C). The type LP of an
  S(17,18,36) relative to the cycles (types up to D_L ≀ S_m) with "near-alternating sets avoid fixed
  colours, alternating sets avoid moved colours" is feasible for order 4 (all f) and order 6 (f = 1,4,7)
  (`sym_even_order_lp.py 4 9 …`, `6 6 …`).
- *Order 9 at k = 18.* For v of order 9 the per-colour count of v-invariant blocks through a 9-cycle is
  ≡ λ_9 ≡ 0 (mod 3), so all six unions of two 9-cycles share one colour; λ_0 ≡ 0 (mod 3): consistent.

## 7. The Frobenius case at k = 18 (task 3)

Setting: G ⊇ Z19⋊⟨u⟩, u: x ↦ 7x on O = Z19, u fixes y, y' ∈ F and has five 3-cycles on F. Colour 0
(of F ∪ {0}) is u-fixed, M_y and M_{y'} are ×7-invariant, and T_{y,uz} = 7T_{y,z}. By the Lemma of
`cyclic_star_coloring.md`, G(M_y) has a 16-colouring with col(7t) = π(col(t)), π = (y') + five 3-cycles;
its π-fixed class T_0 = T_{y y'} is a ×7-invariant completion of (M_y, M_{y'}). (`sym_frob19.py`.)

- **Computed.** Z19 has 93 ×7-invariant starters in 19 classes under Z19^*. For each class, 74–80
  invariant starters N are disjoint from it, 15–35 of them admit a ×7-invariant completion, and the
  numbers of invariant completions T_0 per class are 27,21,29,23,28,24,45,26,30,41,22,18,21,28,29,31,30,
  30,30: **531 base cases (M_y, T_0)** in all (`python3 sym_frob19.py inv`, each completion re-verified:
  51 orbits, 153 pairs once, ×7-invariant). So the invariant class alone excludes nothing.
- **Computed.** With T_0 fixed, the u-quotient exact cover (`sym_frob19.py emit 0 fix`; items: triples,
  (orbit, colour), ({0,a}, colour) primary, ({a,b}, colour) secondary; options: u-orbits of
  (triple, colour)) has 1920 primary + 2304 secondary items and 3846 options. Knuth's estimator
  (`./xc estimate 20000 s < frob_c0_T0.xc`, s = 1, 2): 7.92·10^16 and 8.01·10^16 nodes, no
  solution sampled. The free instance (T_0 not fixed) has 4290 options.
- **Speculation (estimate).** The 15 moved colours carry the centralizer Z3≀S5 of π (order 29160), not
  broken in the instance; dividing gives ≈3·10^12 nodes per base case, ≈1.5·10^15 for all 531, about
  30–50 CPU-years at 1–1.6·10^6 nodes/s. Not feasible here; for comparison the p = 17 analogue (one
  starter class) needed ~10^11 nodes after the list-based split, and at p = 19 a single completion list
  is estimated at 6·10^12 nodes (`cyclic_star_coloring.md` §5).
- **Computed (cheapest sub-case).** CaDiCaL 3 on base case (class 0, T_0 #0) with one moved colour
  fixed on one triple (3846 variables, 389,370 clauses, `sym_xc2cnf.py`): UNKNOWN, stopped after about
  25 minutes wall clock (about 5 CPU-minutes at nice 19 on the loaded machine). Undecided.

Lean: `lean/k18_involution.lean` proves the graph step of Theorem C (`edge_set_card_ge_three`, `no_edge_coloring`); the theorem itself is not yet formalized (🚧).

## 8. Scripts (`scripts/`)

| Script | Purpose | Run time |
|---|---|---|
| `sym_k18_involution.py` | Theorem C: λ values, design checks, window scan | ~1 min |
| `sym_lsqs10.py` (needs `xc`) | no LSQS(10); controls LSTS(7), LSTS(9) | 2 s |
| `sym_cycle_coloring_scan.py` | Proposition D for k ≤ 200 (`python3 -B`) | ~1 min |
| `sym_k18_orders.py` | element orders at k = 18 (`python3 -B`) | ~1 min |
| `sym_union_colors.py`, `sym_union_colors_sym.py`, `sym_union_colors_fpf.py` | per-colour union congruences (MILP) | s–15 min |
| `sym_even_order_lp.py` | type LPs for orders 4, 6 at k = 18 | ~1 min |
| `sym_frob19.py`, `sym_xc2cnf.py` | Frobenius reduction, instances, CNF | ~5 min for `inv` |

Confidence: C and D are short and I rechecked every number; A is confirmed by the repository's Lean
proof. The Frobenius estimate is heuristic (heavy-tailed estimator, symmetry factor assumed).
