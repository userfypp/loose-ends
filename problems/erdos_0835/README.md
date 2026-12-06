# Erdős #835

Is there a k > 2 for which the k-subsets of {1, …, 2k} can be colored with k+1 colors so that every (k+1)-subset sees all k+1 colors? Equivalently, is χ(J(2k, k)) = k+1 for some k > 2?

It was known to fail for 3 ≤ k ≤ 9, for every odd k, and, by Ma and Tang, whenever k+1 is composite. That leaves k ≥ 10 with k+1 prime.

**Status: partial.** k = 10 and k = 12 are impossible, so χ(J(20, 10)) ≥ 12 and χ(J(24, 12)) ≥ 14.

## Proof

Two k-sets that share k−1 points lie in one (k+1)-set, so they get different colors. Now fix a (k−1)-set U. The k+1 sets U ∪ {y} pairwise share U, so they take all k+1 colors, each exactly once. Every color class is therefore a Steiner system S(k−1, k, 2k). Taking derived designs k−5 times leaves an S(4, 5, k+5). No S(4, 5, 15) exists (Mendelsohn and Hung, 1972), and no S(4, 5, 17) either (Östergård and Pottonen, 2008). That rules out k = 10 and k = 12. [paper.tex](paper.tex) has the details.

The method stops there: k = 16 would need to rule out an S(4, 5, 21), and k = 18 an S(6, 7, 25). Nobody knows whether those exist. For any k ≥ 7 the same chain would also give an S(6, 7, k+7), and no Steiner system with t ≥ 6 has ever been constructed explicitly.

The same two cases were found independently, a day earlier, in [formal-conjectures pull request #8338](https://github.com/google-deepmind/formal-conjectures/pull/8338) (26 November 2026).

## Lean

`Erdos835.steiner_of_property` turns a coloring into a Steiner system S(t, t+1, k+1+t) for every t < k. `not_property_10` and `not_property_12` take the nonexistence of S(4, 5, 15) and S(4, 5, 17) as explicit hypotheses, because those facts come from exhaustive computer searches. `Property` is copied verbatim from formal-conjectures.

| File | Contents |
|---|---|
| `steiner.lean` | Steiner systems and derived designs |
| `coloring.lean` | the property, and why each color class is a Steiner system |
| `symmetry.lean` | Section 14 of the notes: fixed points of a symmetry carry a smaller Steiner system; Corollary 14.2 |
| `involution.lean` | Section 10 of the notes: Proposition 10.3 (reverse Steiner triple systems) and Corollary 10.4 |
| `prime_order.lean` | Theorem 6.1(3) of the notes; no symmetry of order 11 or 13 at k = 16 (part of Corollary 6.2) |
| `color_fixing.lean` | Section 2 of the notes: permutations that preserve every color class; trivial at k = 16 |
| `fixed_bound.lean` | A symmetry g ≠ 1 fixes at most k points (exactly k only if k = q or 2q, q prime); at most 15 at k = 16 and 17 at k = 18; prime orders > k+1 are impossible; at k = 16 the prime orders are among 2, 3, 5, 7, 17; for k ≡ 2, 4 (mod 8), k ≥ 6, involutory symmetries are fixed-point-free and D_{k+1} is impossible |
| `pair_count.lean` | Section 12 of the notes: block counts relative to an involution; Corollary 12.2 for k = 18, 22, 30, 46; Proposition 12.3 and Corollary 12.4 (k = 18) |
| `main.lean` | the main theorem and the cases k = 10 and k = 12 |

`symmetry.lean` checks Section 14 of the research notes in Lean. `fixed_points_steiner`: let a symmetry (g, γ) of a coloring of the k-sets of a 2k-set have e fixed points, and let I be a g-invariant set of non-fixed points with |I| + s = k and 1 ≤ s ≤ e − 1. Then e = 2s, exactly s + 1 colors are fixed, and each fixed color gives an S(s−1, s, 2s) on the fixed points. Unlike the written proposition, it needs no prime order and does not state P(s) itself, only the Steiner systems. `symmetry_order_five`: a coloring with property 18 has no symmetry with g⁵ = 1 and exactly 6 fixed points (Corollary 14.2), with no external hypothesis.

`involution.lean` checks Proposition 10.3 and Corollary 10.4. `sts_involution_one_fixed`: a Steiner triple system on v points with an involutory automorphism that fixes exactly one point has v ≡ 1 or 3 (mod 8). This is Doyen's classical condition for reverse Steiner triple systems. `involution_fixed_points`: let k be even, and let a symmetry (g, γ) of a coloring with property k have g² = 1 and e fixed points with 2 ≤ e ≤ k − 2. Then k ≡ 0 or 6 (mod 8). So for k ≡ 2, 4 (mod 8) an involutory symmetry fixes no point or at least k − 1 points.

`prime_order.lean` checks Theorem 6.1(3) of the notes (`invariant_blocks_modEq`). For a symmetry with g^q = 1, q prime, a fixed color i and a g-invariant set T, it counts the g-invariant blocks of color i that contain T: their number is congruent mod q to the number L of all blocks of color i that contain T, where L·(k − |T|) = C(2k − |T|, k − 1 − |T|). `no_symmetry_order_eleven` and `no_symmetry_order_thirteen` show that a coloring with property 16 has no symmetry of order 11 or 13 (part of Corollary 6.2).

`color_fixing.lean` checks Section 2 of the notes. `color_fixing_prime`: if a permutation g ≠ 1 of the points with g^q = 1, q prime, preserves every color class of a coloring with property k (k ≥ 2), then g has no fixed point, q ∣ k and q ∣ k/q + 1. `color_fixing_k16`: for a coloring with property 16, every permutation of the points that preserves every color class is the identity.

`fixed_bound.lean` applies Section 14 to a power of prime order: a symmetry g ≠ 1 of a coloring with property k fixes at most k points, and exactly k only if k = q or k = 2q for a prime q (`fixed_points_le`). Hence at most 15 fixed points at k = 16 and at most 17 at k = 18 (`fixed_points_le_k16`, `fixed_points_le_k18`), as in Corollary 6.2 and Proposition 11.1(1). `no_symmetry_large_prime`: a symmetry of prime order q > k + 1 acts trivially on colors, so it is trivial by Proposition 2. With the orders 11 and 13 this gives `prime_order_k16`: at k = 16 a nontrivial symmetry of prime order q has q ∈ {2, 3, 5, 7, 17}, the prime orders of Corollary 6.2. `involution_fpf` and `no_involution_normalizing` (Corollary 10.5 of the notes): for every k ≥ 6 with k ≡ 2, 4 (mod 8), every involutory symmetry is fixed-point-free, and if k+1 is prime no involutory symmetry normalizes a subgroup of order k+1, so the symmetry group contains no D_{k+1}.

`pair_count.lean` checks Corollary 12.2 of the notes for k = 18, 22, 30 and 46 (`no_involution_two_fixed_k18`, …): no involutory symmetry of a coloring with property k has exactly two fixed points. The proof is a new double count with weights, an alternative to the generating-function proof of Proposition 12.1. `two_fixed_count` is the general identity. For each k, the weights come from `scripts/pair_weights.py` and Lean checks them. `matching_identity` is Proposition 12.3 in the same form, and `fpf_involution_fixed_colors_k18` is Corollary 12.4 at k = 18: a fixed-point-free involutory symmetry fixes at least 3 colors. `involution_fpf_k18`: every involutory symmetry g ≠ 1 at k = 18 is fixed-point-free (Corollary 10.4 and Section 14 combined).

## Structural research (work in progress)

[Research notes](research_notes.md) give written proofs of an odd-graph cover formulation, a restriction on color-preserving point permutations (in particular, a hypothetical coloring for k = 16 has trivial color-fixing group), and a lower bound of $2^k$ on the size of each two-color component. These are not Lean-verified and do not rule out a new value of k. Novelty has not been established.

Part II of the notes (5 December 2026) classifies the possible symmetries of a hypothetical coloring when colors may also be permuted. For k = 16 the symmetry group embeds in Sym(17), its elements have orders in {1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 17}, and if 17 divides its order it is $\mathbb Z_{17}$ or $D_{17}$; elements of order 11, 13 and 19–31 are impossible. It also records that a coloring for any k ≥ 4 contains a large set of Steiner quadruple systems of order k+4, of which no example of any order is known, that the cyclic case at k = 16 reduces to a cyclic large set of SQS(20) (the analogous cyclic large set of STS(19) exists), the link with the chromatic number of squares of Kneser graphs, and several approaches that give nothing.

Section 10 of the notes uses a parity count mod 4, as for reverse Steiner triple systems, to restrict involutory symmetries. For k ≡ 2, 4 (mod 8) with k+1 prime (k = 18, 28, 36, 42, 52, …), an involutory symmetry fixes no point or at least k points; for k ≤ 60 this means it is fixed-point-free. In particular, for these k no coloring has a dihedral group $D_{k+1}$ of symmetries. For every k, an involution inverting a symmetry of order k+1 fixes exactly one point outside its (k+1)-cycle. For k = 16, Section 7 reports an exhaustive exact-cover search for a $D_{17}$-invariant cyclic large set of SQS(20), which a $D_{17}$-symmetric coloring would need. The search finished: no such large set exists, so a coloring for k = 16 with a symmetry of order 17 has symmetry group exactly $\mathbb Z_{17}$ (Theorem 7.3, computer-assisted). For k = 18, Section 11 shows that if 19 divides the order of the symmetry group, the group is $\mathbb Z_{19}$ or $\mathbb Z_{19}\rtimes\mathbb Z_3$. Section 12 proves by counting that an $S(m-1,m,2m+1)$ with $m\equiv 1 \pmod 4$ has no involution with exactly one fixed point; hence for k ≡ 2 (mod 4) no involutory symmetry has exactly two fixed points, $D_{k+1}$ is impossible (also for k ≡ 6 mod 8, e.g. k = 22, 30), and $D_{k+1}$ remains possible only for k ≡ 0 (mod 8). It also gives a linear identity for any $S(k-1,k,2k)$ and any perfect matching of its points, which forces a fixed-point-free involutory symmetry to fix at least 3 colors at k = 18. Section 13 shows that a symmetry of order k+1 turns the top levels of a color class into k−1 starters of $\mathbb Z_{k+1}$ that partition the pairs of $\mathbb Z_{k+1}\setminus\{0\}$, with cyclic large sets of STS(k+3) on each two of them; such configurations exist at k = 16 and k = 18, so this rules out nothing new. Section 14 shows that if s = k − iq lies strictly between 0 and the number e of fixed points of a symmetry of prime order q, then e = 2s and the fixed points carry a coloring with P(s). At k = 18 this excludes symmetries of order 5 with 6 fixed points (s = 3), and for larger k it removes further types. Section 2, Section 14, Proposition 10.3 and Corollary 10.4 of Section 10, Theorem 6.1(3) with the orders 11 and 13 of Corollary 6.2, Corollary 12.2 for k = 18, 22, 30, 46, and Proposition 12.3 with Corollary 12.4 at k = 18 are checked in Lean (`color_fixing.lean`, `symmetry.lean`, `involution.lean`, `prime_order.lean`, `pair_count.lean`). The other results are not. None of these results rules out a new value of k, because a coloring need not have any symmetry.

## Scripts

| Script | Checks | Result |
|---|---|---|
| [`check_structural.py`](scripts/check_structural.py) | Balanced identities, negative controls and prime-order cycle types for $2\le k\le100$ | Passed (17,635 cycle types) |
| [`check_symmetry.py`](scripts/check_symmetry.py) | Admissible prime-order symmetries for candidate $k\le60$, element orders for $k=16$, checks on the $k=2$ coloring and on $S(3,4,8)$, negative controls | Passed |
| [`cyclic_large_set.py`](scripts/cyclic_large_set.py) | Verifies a cyclic large set of STS(19) under $\mathbb Z_{17}$; emits the cyclic LSQS(20) exact-cover instance | Verified; LSQS(20) instance unsolved |
| [`dlx.c`](scripts/dlx.c) | Exact-cover solver (dancing links) used for the search above | Finds the STS(19) base in seconds; too weak for order 20 |
| [`johnson_recursion.py`](scripts/johnson_recursion.py) | Recursive Johnson bound for $A(2k,4,k)$ with exact small seeds | Excludes only $k=10,12$ up to $k=70$ |
| [`xc.c`](scripts/xc.c) | Exact cover with secondary items (dancing links), counting or listing all solutions | Reproduces n-queens, perfect-matching and STS(7)/STS(9) counts |
| [`d17_lsqs20.py`](scripts/d17_lsqs20.py) | Exhaustive search for a $D_{17}$-invariant cyclic LSQS(20) (2071 classes); controls on LSTS(19); small orders 10, 14, 16 | Controls pass; small orders: none; order 20: none (all 2071 classes, [`d17_results.txt`](scripts/d17_results.txt)) |
| [`odd_graph_involution.py`](scripts/odd_graph_involution.py) | Propositions 12.1 and 12.3: generating polynomials, sign of the transversal count for $m\le401$, Fano plane, exhaustive checks on $S(4,5,11)$, $S(3,4,8)$ and $S(5,6,12)$, negative controls | Passed |
| [`pair_weights.py`](scripts/pair_weights.py) | Weights of the double-counting proof of Proposition 12.1: c₀ = (−1)^h and the formula for r(m), odd m ≤ 101; prints the tables used in `pair_count.lean`; negative control with the wrong sign of c₀ | Passed |
| [`starter_factorization.py`](scripts/starter_factorization.py) | Section 13: starters of $\mathbb Z_p$, partitions of the pairs of $\mathbb Z_p\setminus\{0\}$ into starters (p ≤ 19, also with the $D_{17}$ and Frobenius symmetries), cyclic completions of pairs of starters; negative control | none for p ≤ 11; p = 13: 4, all with non-completable pairs; p = 17, 19: exist |
| [`fixed_points.py`](scripts/fixed_points.py) | Section 14: types surviving Theorem 6.1 whose fixed points would carry a coloring with P(s) for an excluded s, candidates $k\le200$; key step on all automorphisms of $S(3,4,8)$; negative control | Passed; at $k=18$ removes order 5 with 6 fixed points; nothing at $k=16$ |
| [`symmetry_lattice.py`](scripts/symmetry_lattice.py) | Section 14: linear obstructions mod $p^a$ (with [`span_mod.c`](scripts/span_mod.c)) for the derived large sets of every prime-order symmetry type at $k=16,18$; controls against Proposition 10.3 and brute force | Only obstruction: $k=18$, order 5 with 6 fixed points (Corollary 14.2) |
| [`dihedral_parity.py`](scripts/dihedral_parity.py) | Proposition 10.1 against exhaustive search for primes $5\le P\le19$, term-by-term check of the parity count, reverse STS, multipliers of order 3, negative control | Passed |
| [`local_lattice.py`](scripts/local_lattice.py) | Linear certificates over $\mathbb Z/p^a$ for the exact covers above: reproduces Proposition 10.1 mod 2; none for the $D_{17}$-invariant LSQS(20) | Passed |
| [`k18_symmetry.py`](scripts/k18_symmetry.py) | Section 11: admissible symmetry types at $k=18$, multipliers normalizing a $(k+1)$-cycle ($k=16$: orders 1, 2; $k=18$: orders 1, 3), Sylow counts, parity identity for SQS with a fixed-point-free involution, negative controls; optional size estimate for the $\mathbb Z_{19}\rtimes\mathbb Z_3$ case | Passed; the $\mathbb Z_{19}\rtimes\mathbb Z_3$ search is out of reach (about $2\cdot10^{18}$ nodes) |

## Prior and independent work

See the [problem page](https://www.erdosproblems.com/835), [forum](https://www.erdosproblems.com/forum/thread/835) and [literature summary](https://erdosproblems.ai/wiki/problems/set_systems/E0835). The latter records earlier exclusions of k = 10,12 in December 2025 and the derived-design argument in May 2026, as well as earlier complement-symmetry arguments. Direct verification of these forum dates remains pending; see the audit in the research notes. The original paper is unchanged.
