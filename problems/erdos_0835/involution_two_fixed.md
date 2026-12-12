# Erdős #835: an involutory symmetry cannot have exactly two fixed points

**Result (proved, no computer).** Let k ≥ 4 be even. No coloring with P(k) has a symmetry (σ, γ)
with σ an involution of the 2k points with exactly two fixed points. Consequently:

1. for every k ≡ 0 (mod 4), k ≥ 8, a coloring with P(k) has no involutory symmetry at all, so its
   symmetry group has odd order (this replaces Corollary 15.4(3) of the research notes, which only
   said "exactly two fixed points" for k ≡ 0 (mod 8));
2. for every even k ≥ 6 with k+1 prime, the symmetry group contains no dihedral group D_{k+1}.
   This closes the last open residue class k ≡ 0 (mod 8) (k = 16, 40, 72, 88, 96, 112, 136, 192, …);
   Corollary 12.5 had the other classes;
3. at k = 16 it gives a computer-free proof of the D_17 part of Theorem 7.3 and of
   `cyclic_star_coloring.md` Section 4, and: element orders lie in {1, 3, 5, 7, 15, 17}; if 17 divides
   |G| then G = ℤ_17; otherwise |G| divides 105.

The argument is a small extension of Theorem 15.2 (transversal ↦ complement) combined with
Proposition 12.3, exactly as in Corollary 12.5. The new input is one line: with two fixed points
x, y, a transversal B of τ = σ∘(x y) and its neighbour (x y)B have colors exchanged by γ, so no
transversal has a γ-fixed color (T = 0). Corollary 12.5 only used T ≥ 0, which is enough for
k ≡ 2 (mod 4) but not for k ≡ 0 (mod 4). The dihedral structure (starters, completions, G(M*))
is not needed at all.

Labels: **Proved** = full proof below; **Computed** = script, command and output given.

## 1. Notation

As in the notes: X = [2k], c the coloring, C_i the class of color i, an S(k−1, k, 2k). A symmetry is
a pair (σ, γ) with c(σA) = γ(c(A)) for every k-set A. Two k-sets sharing k−1 points lie in a common
(k+1)-set and have different colors. For k even, c(A^c) = c(A) (Lemma 15.1; Lean `col_compl`).

Let σ be an involution of X with exactly two fixed points x, y, so σ has k−1 transpositions. Put
τ = σ∘(x y): a fixed-point-free involution whose pairs are {x, y} and the k−1 transpositions of σ.
A *transversal* is a k-set meeting every pair of τ in one point; a *union* is a union of k/2 pairs
of τ. There are 2^k transversals and C(k, k/2) unions. For a class C_i let T_i and I_i be the
numbers of transversals and unions in C_i.

**Proposition 12.3** (notes; Lean `matching_identity` with `mweight_spec_even`, `class_unions_le`).
For any S(k−1, k, 2k), k even, and any perfect matching of its points,
T − (−1)^{k/2} I = (2^k − (−1)^{k/2} C(k, k/2))/(k+1).

## 2. The lemma and the theorem

**Lemma 1 (Proved).** If (σ, γ) is a symmetry and σ is an involution with exactly two fixed points
x, y, then for every transversal B of τ:
(a) σB = (x y)(B^c);  (b) c((x y)B) = γ(c(B));  (c) γ(c(B)) ≠ c(B).
Every union of τ-pairs is σ-invariant, so its color is fixed by γ.

*Proof.* (a) B contains exactly one of x, y, say x, and one point of each transposition of σ:
B = {x} ∪ U. Then σB = {x} ∪ σU, while B^c = {y} ∪ σU, so (x y)(B^c) = {x} ∪ σU = σB. The case
y ∈ B is the same with x, y exchanged.
(b) By (a), the definition of a symmetry and complement invariance,
c((x y)B^c) = c(σB) = γ(c(B)) = γ(c(B^c)). As B runs over all transversals so does B^c; rename.
(c) B and (x y)B are distinct k-sets sharing the k−1 points of B ∖ {x, y}, so their colors differ;
by (b) the second color is γ(c(B)).
A union of τ-pairs is a union of transpositions of σ, possibly together with {x, y}; it is
σ-invariant, so c(U) = c(σU) = γ(c(U)). ∎

**Theorem 2 (Proved).** Let k ≥ 4 be even. No coloring with P(k) has a symmetry (σ, γ) with σ an
involution with exactly two fixed points.

*Proof.* Let Φ be the set of γ-fixed colors and f = |Φ|. By Lemma 1(c), T_i = 0 for every i ∈ Φ.
By the last sentence of Lemma 1, every union lies in a class C_i with i ∈ Φ; so f ≥ 1 and
Σ_{i∈Φ} I_i = C(k, k/2) =: C. Sum Proposition 12.3 (matching τ) over i ∈ Φ and multiply by k+1:

  −(−1)^{k/2} (k+1) C = f (2^k − (−1)^{k/2} C).

*k ≡ 0 (mod 4).* The left side is −(k+1)C < 0 and the right side is f(2^k − C) > 0, since
C < 2^k. Contradiction (no information on f is needed beyond f ≥ 1).

*k ≡ 2 (mod 4).* The equation reads (k+1)C = f(2^k + C). A σ-invariant (k+1)-set (one fixed point
and k/2 transpositions) exists, so by Theorem 6.1(1) γ is conjugate to σ restricted to it and
f = 1. Then kC = 2^k. But 2^k = Σ_j C(k, j) ≤ 2 + (k−1)C < kC because C ≥ 3. Contradiction. ∎

For k ≡ 2 (mod 4) this is Corollary 12.5 again (there T ≥ 0 sufficed). For k = 2 the equation
holds with equality (kC = 4 = 2^k), as it must: the P(2) coloring by the three perfect matchings of
[4] has 6 involutory symmetries with two fixed points (Section 5, check 1).

**Remark.** The proof uses only: complement invariance (k even), "σ fixes exactly two points", and
Proposition 12.3 for one or more fixed color classes. It does not use k+1 prime, Theorem 7.3,
starters, or any cyclic structure. For an involution with e ≥ 4 fixed points the same move gives
σB = π(B^c) with π a product of e/2 transpositions of fixed points, and B, πB are not adjacent; but
e ≤ 2 for even k ≥ 6 anyway (Lean `involution_fixed_le_two`).

## 3. Consequences

**Corollary 3 (Proved).** Let k ≥ 6 be even.
1. Every involutory symmetry is fixed-point-free.
2. If k ≡ 0 (mod 4), there is no involutory symmetry, and the symmetry group G has odd order.
3. If k ≡ 2 (mod 4), every involutory symmetry is fixed-point-free and fixes every color.

*Proof.* An involution fixes an even number e ≤ 2 of points (Lean `involution_fixed_le_two`), and
e ≠ 2 by Theorem 2. (2) Corollary 15.3 (Lean `no_fpf_involution_mod4`) excludes e = 0; a group
without involutions has odd order (Cauchy). (3) Theorem 15.2. ∎

For k ≡ 4 (mod 8), (2) was Corollary 15.4(2). For k ≡ 0 (mod 8) it is new: it removes the
involutions with two fixed points that Corollary 15.4(3) left.

**Corollary 4 (Proved).** Let k ≥ 6 be even with p = k+1 prime. No coloring with P(k) has a
symmetry group containing D_p (an element g of order p and an involution σ with σgσ = g^{−1}).

*Proof.* g is a p-cycle O and fixes F, |F| = k−1 odd (Corollary 10.2). σ preserves O and acts on it
as x ↦ c − x, which fixes exactly one point; σ preserves F, of odd size, so it fixes a point of F.
So σ fixes at least 2 points, contradicting Corollary 3(1) (or directly: exactly 2 by
`involution_fixed_le_two`, contradicting Theorem 2). ∎

So D_{k+1} is impossible for every candidate k; the earlier results covered k ≢ 0 (mod 8)
(Corollary 12.5) and k = 16 by computer (Theorem 7.3; `cyclic_star_coloring.md` Section 4).

**Corollary 5 (k = 16, Proved modulo the cited results of the notes).** Let G be the symmetry group
of a coloring with P(16). Then G has odd order, its element orders lie in {1, 3, 5, 7, 15, 17}
(Section 15's list {1, 2, 3, 5, 7, 14, 15, 17} without the even orders), if 17 divides |G| then
G = ℤ_17 (Corollary 6.3(4) leaves ℤ_17 and D_17), and otherwise |G| divides 3·5·7 = 105 (Section 15
gave 210). In particular Theorem 7.3's conclusion "a symmetry of order 17 forces G = ℤ_17" no longer
needs the computer search; the search remains an independent check.

What remains open in the cyclic route: G = ℤ_p (k = 16: the 242 starter classes of
`cyclic_star_coloring.md` Section 5, classes 0–68), and of course colorings with trivial or
odd-order symmetry.

## 4. Other facts about the dihedral configuration (Proved, now superseded)

Recorded because they were derived before Theorem 2 was found; they are consistent at every
derived level and give no contradiction by themselves. Setting of `cyclic_star_coloring.md` §4,
σ: x ↦ −x on ℤ_p, fixed point y0 ∈ F, colors j ↦ −j.

- T_{σy,σz} = −T_{yz} (σ maps (F∖{y,z}) ∪ t of color 0 to (F∖{σy,σz}) ∪ (−t) of color 0). Hence
  T_{y0,σz} = −T_{y0,z}, T ∩ (−T) = ∅ for z ≠ σz in F∖{y0}, and T_{z,σz} = −T_{z,σz}: the completion
  of (M_z, −M_z) is negation-invariant, it contains every {0, a, −a}, and the derived STS(p+2) on
  ℤ_p ∪ {z, σz} is the system of Proposition 10.1(ii), which exists for p ≡ ±1 (mod 8).
- At every level, every σ-invariant k-set has color 0 (γ fixes only color 0), so for a σ-invariant
  D ⊂ F the derived system S_0 contains all σ-invariant subsets of the right size. At level 4 (the
  SQS(p+3) on ℤ_p ∪ {y0, z, σz}) its blocks inside ℤ_p include all C((p−1)/2, 2) sets {a, −a, b, −b}
  and the blocks {y0, 0, a, −a}, {z, σz, a, −a}, {y0, 0, z, σz}; these are mutually consistent.
- Negation acts freely on V(M*) (a negation-invariant triple is {0, a, −a}, which contains a pair of
  M*), and the 14 classes of a σ-symmetric coloring of G(M*) at p = 17 come in 7 pairs {T, −T}.
  A direct search for such a coloring at p = 17 (requested as a fast independent check) was not
  run: Corollary 4 makes it logically redundant, and the existing Theorem 7.3 and §3 computations
  already cover the case.

The section-9 observation that dihedral cyclic large sets at the quadruple level have no linear
certificate is consistent with Theorem 2: the obstruction lives only at the top level, where
complement invariance (Lemma 15.1) holds; derived systems are not complement-closed.

## 5. Checks (Computed)

Script: [`scripts/check_two_fixed.py`](scripts/check_two_fixed.py)
(standard library). Command: `python3 check_two_fixed.py` (about 4 s). Output:

    k=2: 24 symmetries, 6 involutions with two fixed points, all checks pass
    k=4: Proposition 12.3 holds on all 105 perfect matchings; wrong sign fails on 49
    k=6: Proposition 12.3 holds on all 10395 perfect matchings; wrong sign fails on 6435
    arithmetic: T = 0, I = C(k,k/2) contradicts Proposition 12.3 for every even 4 <= k <= 1000; consistent at k = 2

1. k = 2: on the P(2) coloring, for each of the 6 involutory symmetries with two fixed points, every
   τ-transversal has a γ-moved color, c((x y)B) = γ(c(B)), every union has the fixed color, there
   is exactly one fixed color, and Proposition 12.3 holds with T = 0, I = 2 (the equality case).
2. Proposition 12.3 on every perfect matching of S(3,4,8) (built as AG(3,2)) and of S(5,6,12)
   (built as the PSL(2,11)-orbit of a hexad and verified to be an S(5,6,12)), with a wrong-sign
   negative control. This is independent of `scripts/odd_graph_involution.py`.
3. The final contradiction, for every even 4 ≤ k ≤ 1000 and every f ≥ 1 when k ≡ 0 (mod 4); as a
   control, the value T = (2^k + kC)/(k+1) that Corollary 12.5 allows for k ≡ 0 (mod 4) satisfies
   the identity, so the new input T = 0 is what produces the contradiction.

No P(k) coloring with k ≥ 4 is known, so Lemma 1 cannot be tested beyond k = 2; its proof is four
lines and each step is an existing Lean lemma or a definition.

## 6. Formalization

Done in `lean/two_fixed.lean`: `no_involution_two_fixed_mod4`, `no_involution_two_fixed_even`, `involution_fpf_even`, `no_involution_mod4`, `no_dihedral_even`, `no_involution_k16`. The Lean proof is shorter than Theorem 2: one union of τ-pairs has a γ-fixed color i₀, no transversal has color i₀, and Proposition 12.3 for the class of i₀ alone gives (k+1)·I = C(k,k/2) − 2^k < 0. The plan below was the starting point.


`no_involution_two_fixed_gen` in `lean/types.lean` already builds τ = g * swap x y, the unique fixed
color i0, the fact that all unions have color i0, and applies `class_unions_le`. To get Theorem 2 for
every even k ≥ 6, drop `hk4 : k % 4 = 2` and add: every B with `sng τ B = k` and `colExt c B = i0` is
impossible. Proof in Lean: B contains exactly one of x, y; `B.map g.toEmbedding = (Bᶜ).map (swap x y)`
(pointwise, as in `fpf_involution_fixes_colors`, lines 274–283 of `lean/complement.lean`); then
`hsym`, `col_compl` and `extInj_of_property` applied to B^c and `(Bᶜ).map (swap x y)`, which share
k−1 points. With T = 0 the existing identity gives `-(k+1) C = 2^k - C` (k % 4 = 0), refuted by
`central_lt_two_pow`. Then `no_dihedral` and `involution_fpf_all` extend to every even k ≥ 6, and
`involution_two_fixed_mod8` becomes a contradiction (odd order for k ≡ 0 mod 8).

## 7. Novelty and suggested updates

Not in the repository: Section 15 treats only fixed-point-free involutions (σB = B^c); Corollary 12.5
uses τ but only T ≥ 0; Corollary 15.4(3) and the README state that for k ≡ 0 (mod 8) involutions with
two fixed points remain and that D_{k+1} remains possible. No literature search was made; the step is
elementary and may be known. Texts to update if accepted: README ("D_{k+1} remains possible only for
k ≡ 0 (mod 8)", Section 15 summary), research notes Corollary 15.4(3) and the k = 16 paragraph after
it, Section 12 closing remark, Theorem 7.3 consequences, `cyclic_star_coloring.md` item 4 (now a
third proof).
