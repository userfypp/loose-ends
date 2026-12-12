# Erdős 835 · Research record, 12 December 2026

[Statement](https://www.erdosproblems.com/835) · [Paper](symmetries.pdf) · [Source](symmetries.tex) · [Prior work](README.md#prior-and-independent-work)

Does there exist a natural number k > 2 and a map from the k-subsets of a 2k-set to k+1 colors such that every (k+1)-set contains a k-set of every color? The target in Lean is `∃ k : ℕ, 2 < k ∧ Erdos835.Property k`. This remains open.

## What changed from 1202451

**[VERIFICADO EN LEAN]** The matching identity and complement method already existed. Pairing the two fixed points of an involution changes the conclusion. A transversal meets its image exactly once, which is forbidden. An invariant design would contain every union of pairs. These two demands contradict the identity. The proof applies to a single design even if it cannot be extended to a coloring.

| Declaration in Erdos835 | Inputs and conclusion |
|---|---|
| `steiner_no_two_fixed` | Even k ≥ 4, a linearly ordered finite point type of size 2k, one S(k−1,k,2k), a permutation squaring to the identity that takes blocks to blocks. Its fixed set cannot have size two. An arbitrary finite set can be labeled in order. |
| `steiner_transversal` | For k ≥ 4 divisible by four, every perfect matching has a transversal in every such design. |
| `involution_fpf_even` | For even k ≥ 6, a coloring with the stated property, a point permutation and a compatible color map. If the permutation squares to the identity and is nonidentity, it fixes no point. The earlier theorem `fpf_involution_fixes_colors` then applies. |
| `symmetry_odd_order_mod_four` | For k ≥ 6 divisible by four, if the symmetry raised to 2m is the identity, its mth power already is. |
| `no_involution_normalizing_even` | For even k ≥ 6 and prime k+1, an involutory symmetry cannot normalize a point subgroup of order k+1. |
| `fixed_points_property` | Adjoin an invariant set of moved points of size k−s. If 1 ≤ s < e, with e fixed points, the fixed points support P(s). |
| `minimal_fixed_bound` | Given an even solution k ≥ 6 and no smaller solution above 2, the number e fixed by a symmetry of prime order p satisfies e ≤ p and, if even, e ≤ 4. |
| `orbit_descent`, `seven_fixed_descent` | For k = qm, q prime, m ≥ 1, all point orbits of size q, m+1 fixed colors and nonzero extension residue, obtain P(m). In particular a symmetry of twelve triples fixing seven colors at k = 18 implies P(6). The contradiction uses Kramer–Mesner externally. |

**[PENDIENTE]** Independent review and Lean verification of the full group argument in the paper. It gives |G| ≤ k² at the least solution, and a separate bound of 21 at k = 16. The least-solution assumption is essential to the proof of the first bound. No existence of a coloring is asserted. All labeled copies counted by orbit-stabilizer can be isomorphic. The full problem includes colorings with trivial point symmetry.

## Exploration and attempts to break the argument

**[VERIFICADO EN PYTHON]** Run the scripts below with assertions enabled. Both use only the standard library. The first builds the designs and checks the Steiner property by deleting one point at a time. Here T counts transversals, I counts unions of pairs.

| k | Matchings | Observed (T,I) | Design involutions with exactly two fixed points |
|---|---:|---|---:|
| 2 | 3 | (0,2), (2,0) | 2 |
| 4 | 105 | (2,0), (4,2), (8,6) | 0 |
| 6 | 10395 | (0,12), (8,4), (12,0) | 0 |

- The matching count would give T = 15968 for the completed involution at k = 16. The graph argument forces T = 0. For k+1 prime beginning at k = 2 the forced values are 0, 8, −8, −136, 1168, 15968, −32264. The lab OEIS lookup returned no exact match. This does not establish priority.
- The linear equation comes from summing centered incidence weights over sets with the same number of singleton pairs. Complementation turns intersection one into adjacency. Orbit counting mod q on the incidence fibers gives the descent. These three tests use exact arithmetic. No evolutionary optimizer or numerical confidence threshold enters the proofs.
- The claim that every matching has a transversal for all even k fails at k = 6. The claim that an involution never has two fixed points fails at k = 2. Reversing the sign in the matching identity fails on each of the three designs. The small test is exhaustive over matchings of the specified designs only.
- The stronger inequality e < p cannot be inferred from the prime-order arithmetic. At k = 18, eleven 3-cycles leave three points. A separate local Z3 test on triples of nine labels with pair counts 1 or 4 was feasible. This relaxation supplied no proof and is not required for reproduction.
- The numerical tests cover the prime table at 16, fixed-point arithmetic through k = 500, and field degrees 1 through 100 for odd primes through 101. The affine check exhausts all translation vectors for cyclic shifts in dimensions 3 and 5 over the corresponding prime fields. Without the bound on the 2-part, degree 8 would also pass the prime-cycle arithmetic. Degree 4 leads to n = 108 and fails the design count.

## Proof audit

The point stabilizer H in Section 4 has odd order. The proof splits according to the largest orbit size L of a normal prime-power subgroup. The nonregular case uses the normalizer of the point stabilizer inside that subgroup. In the regular case one must allow the field automorphism to have the defining characteristic as its order. Counting fixed lifts using coprimality in that case would be invalid. The single Jordan block and the affine calculation handle it separately. The nonsolvable argument bounds the normal odd-order subgroup and its quotient separately. Freeness of two commuting subgroups alone need not imply freeness of their product.

The local definitions `Property`, `colExt`, `ExtInj`, `IsSymm`, `IsSteiner` and `sng` are project definitions, not Mathlib primitives. The definition of `Property` follows formal-conjectures. The auxiliary extension `colExt` is used on sets proved to have size k. The natural-number expressions k−1, k/2−1 and q−1 are guarded by k ≥ 4, evenness and primality respectively in the applications. For a set T of size < k the denominator k−|T| is positive, and `IsSteiner.blocks_through` proves exact divisibility before division. Complement cardinalities are bounded by the ambient size. The mod-three argument handles the floor in the binomial formula. No new axiom or assumed coloring is used to prove existence.

## Reproduction from the repository root

```sh
python3 problems/erdos_0835/scripts/completed_matching.py
python3 problems/erdos_0835/scripts/stabilizer_checks.py
lake build
lake env lean .github/axioms.lean
tectonic -C problems/erdos_0835/symmetries.tex
```

Lean 4.36.0, Mathlib as pinned. The build finished and 98 of 98 central checks on the combined branch printed only propext, Classical.choice and Quot.sound. The lab's lean_audit.py approved prime_order, pair_count, transversal, minimal and orbit_descent. The first two rely on the central axioms file. The pre-existing Palomar challenge templates have placeholders outside these proofs. The PDF was built with Tectonic from the local cache and reviewed as page images. The draft pull request includes the paper.

**[LISTO PARA FORMALIZAR]** The remaining group-theoretic parts are written out in Sections 3–6. The hardest external dependencies are Feit–Thompson and Gorenstein–Walter. The status applies to the partial results only.
