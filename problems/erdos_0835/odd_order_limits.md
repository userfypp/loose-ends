# Erdős #835: complement and Steiner identities do not reach odd-order symmetries

*Status: written on 9 December 2026 and committed without an independent review; the agent that wrote it was stopped before finishing. Treat the proofs as unchecked.*

**Summary.** Note 1 (`involution_two_fixed.md`) combined complement invariance c(A^c) = c(A), a
symmetry, and Proposition 12.3. Here I ask how far that combination can go against the symmetries
that are left. The answer is negative, and it can be made precise:

1. *(Proved.)* A general form of Proposition 12.3. For any group H of point permutations, the
   H-invariant linear identities satisfied by every S(k−1, k, 2k) are exactly the combinations of
   the "type equations", and they leave t_k(H) − t_{k−1}(H) free parameters, where t_j(H) is the
   number of H-orbits on j-sets.
2. *(Proved, Lemma 1.)* If every cycle of h has odd length, then |A ∩ hA| ≥ c(h)/2 for every k-set
   A, where c(h) is the number of cycles. So (hA)^c is never adjacent to A when c(h) ≥ 3. Hence
   complement invariance forces no color for any symmetry of odd order with at least 3 cycles,
   which covers every nontrivial symmetry at k = 16 and, after note 1, every symmetry for
   k ≡ 0 (mod 4). The transversal trick of Theorem 15.2 and note 1 needs cycles of even length.
3. *(Proved, Proposition 3.)* For a prime-order type (q, m, e; a, f), a contradiction can be derived
   linearly from the Steiner equations, property P, nonnegativity, complement invariance,
   g-equivariance and the colors forced by adjacency if and only if one explicit small linear
   program on H-types is infeasible (H the centralizer of g).
4. *(Computed.)* At k = 16 that program is feasible for q = 3 and q = 5 (exact rational
   solutions), and for q = 7 in floating point. The integer type-count program with the
   congruences mod q and 2q also has exact integer solutions for q = 3 and q = 5.
5. *(Proved.)* For the cyclic case G = ℤ_17 (and every k+1 = p), the uniform point x ≡ 1/(k+1)
   satisfies every such constraint. So no argument of this kind can exclude it; one needs
   integrality.

So this tool has nothing left to say about k = 16, unless it is combined with integrality at a finer
level than H-types (Section 6).

## 1. Identities for S(k−1, k, 2k) relative to a point structure (Proved)

Let |X| = 2k and H ≤ Sym(X). For a function h on (k−1)-sets let ∂*h(B) = Σ_{U⊂B, |U|=k−1} h(U).
For every S(k−1, k, 2k) S, Σ_{B∈S} ∂*h(B) = Σ_U h(U), because each U lies in exactly one block.

**Proposition 1.** Let F be an H-invariant function on k-sets. Then F = ∂*h for an H-invariant h if
and only if F is orthogonal to every H-invariant balanced function (one with Σ_{B⊇U} φ(B) = 0 for all
U). In that case Σ_{B∈S} F(B) = (k+1)^{−1} Σ_B F(B) for every S(k−1, k, 2k). The space of such F has
dimension t_{k−1}(H); the complementary space of H-invariant balanced functions has dimension
t_k(H) − t_{k−1}(H).

*Proof.* The image of ∂* is the orthogonal complement of ker ∂, which is the space of balanced
functions. Both maps commute with H, so the same holds inside H-invariant functions: average h over
H. The inclusion matrix of (k−1)-sets versus k-sets of a 2k-set has full rank C(2k, k−1)
(Gottlieb–Kantor), so ∂* is injective and its H-invariant image has dimension t_{k−1}(H). The value
of the sum follows from 1_S − 1/(k+1) being balanced. ∎

In coordinates, let n(τ) be the number of blocks of H-orbit (type) τ. The identities are spanned by
the *type equations* Σ_τ a(σ, τ) n(τ) = |σ|, one for each (k−1)-type σ, where a(σ, τ) is the number of
(k−1)-subsets of type σ of one k-set of type τ. Proposition 12.3 is the case of the centralizer of a
fixed-point-free involution: there t_k − t_{k−1} = 1, so all type counts are affine in one number.
Free dimensions at k = 16 (`frac_lp.build`, the type counts printed by the command in Section 5):

| structure (cycles of g) | t_16 | t_15 | free |
|---|---|---|---|
| 15 two-cycles + 2 fixed (note 1) | 24 | 23 | 1 |
| 10 three-cycles + 2 fixed | 54 | 53 | 1 |
| 6 five-cycles + 2 fixed | 444 | 432 | 12 |
| 4 seven-cycles + 4 fixed | 4767 | 4584 | 183 |

For the 3-cycles the analogue of Proposition 12.3 is elementary (Proved, for k ≡ 4 mod 6 with
m = (2k−2)/3 three-cycles and 2 fixed points). Let W be a union of r = (k−1)/3 cycles. The block
through W is W plus a fixed point (a g-invariant block) or W plus one point of another cycle. So
I + n(F₁) = C(m, r), where F₁ is the second type. A g-fixed color avoids F₁ (Theorem 6.1-type
adjacency), so each of the f = 2 fixed classes contains exactly C(m, r) = 252 (at k = 16) of the
2·C(m, r) invariant k-sets. Since the free dimension is 1, this fixes every type count of a fixed
class. `scripts/odd_q3_identity.py` confirms this exactly for k = 4, 10, 16 and 22: the balanced function is −2/(k−1) on F₁
when normalized to 1 on the invariant type. The counts are consistent (Section 4), so no
contradiction.

## 2. Complement forces nothing for odd-order symmetries (Proved)

**Lemma 1.** Let h be a permutation of the 2k points all of whose cycles have odd length, including
fixed points, and let c(h) be its number of cycles. Then |A ∩ hA| ≥ c(h)/2 for every k-set A.

*Proof.* Let C be a cycle of length ℓ, N = A ∩ C and d = |N| − (ℓ−1)/2. Since |N ∪ hN| ≤ ℓ, we have
|N ∩ hN| ≥ 2|N| − ℓ = 2d − 1, which is at least d when d ≥ 1; and |N ∩ hN| ≥ 0 ≥ d when d ≤ 0.
Summing over the cycles, |A ∩ hA| ≥ Σ d = k − (2k − c(h))/2 = c(h)/2. ∎

The proof of Lemma 1 is an exact count. `scripts/odd_check_odd.py` also verifies the bound by brute force for
every odd cycle type on 2k ≤ 14 points, and checks that it fails with 2-cycles.

**Corollary 2.** Let (h, γ) be a symmetry of a coloring with P(k), h of odd order with c(h) ≥ 3, and
let j ≥ 1. Then (h^j A)^c ≠ A and (h^j A)^c is not adjacent to A, for every k-set A.

*Proof.* h^j also has odd order, and each of its cycles lies in a cycle of h, so c(h^j) ≥ c(h) ≥ 3
and |A ∩ h^jA| ≥ 2. Equality (h^jA)^c = A would need |A ∩ h^jA| = 0, and adjacency would need
|A ∩ h^jA| = 1. ∎

In Theorem 15.2 and note 1, complement invariance mattered because σB = B^c, or σB = (x y)B^c, is
adjacent to B. By Corollary 2 these relations never occur for odd order. The only orbit-local
constraints are then the ones without complement: a g-invariant k-set has a fixed color, and a
fixed color avoids every A with |A ∩ g^jA| = k−1. Complement adds only the closure of each class,
which every S(k−1, k, 2k) has anyway (Lemma 15.1). At k = 16 every nontrivial symmetry has odd order
(note 1). The prime orders 3, 5, 7 and 17 give 12, 8, 8 and 16 cycles, and an element of order 15
has 32 points in cycles of lengths 1, 3, 5, 15, so it has at least 4 cycles (32 is not a sum of
two of these lengths). So Corollary 2 applies to every nontrivial symmetry at k = 16. As a check,
in the P(2) coloring (c = 2 for an element of order 3) the sets with |A ∩ gA| = 1 do occur, and their
colors are moved (`scripts/odd_check_odd.py`, item 4).

**Cyclic case.** For g of order p = k+1 there are no fixed colors. Complement relates the top levels
of a class to its bottom levels: (F∖{y}) ∪ P has the same color as {y} ∪ (O∖P), and F ∪ {x} the
same as O∖{x}. Property P at the (k−1)-sets O∖{x, z} is then equivalent to item 2 of
Proposition 13.1, the disjointness of the starters, given item 1. Nothing new.

## 3. What a linear argument can prove: a criterion (Proved)

Fix a prime-order type: g has m q-cycles and e fixed points, and γ has a q-cycles and f fixed
colors. Call a *fractional symmetric coloring* a family of functions x_i ≥ 0 on k-sets, one for
each color i, satisfying:
- Σ_{A⊇U} x_i(A) = 1 for every (k−1)-set U and every color;
- Σ_i x_i(A) = 1 for every A;
- x_{γi}(gA) = x_i(A) and x_i(A^c) = x_i(A);
- x_i(A) = 0 for a fixed color i if |A ∩ g^jA| ∈ {1, k−1} for some j;
- x_i(A) = 0 for a moved color i if A is g-invariant.
Property P on (k+1)-sets, Σ_{A⊂K} x_i(A) = 1, follows from the first and the complement equation.
A real coloring gives a 0/1 solution. By Farkas' lemma, a contradiction can be derived from these
relations by linear combination with nonnegativity iff no fractional symmetric coloring exists.

**Proposition 3.** A fractional symmetric coloring exists iff there is a function y on H-types,
H = (ℤ_q ≀ S_m) × S_e the centralizer of g, such that:
- 0 ≤ y ≤ 1;
- y = 1 on invariant types;
- y = 0 on types with |A ∩ g^jA| ∈ {1, k−1};
- y(τ^c) = y(τ);
- Σ_τ b(σ, τ) y(τ) = f for every (k−1)-type σ.

Here b(σ, τ) is the number of k-supersets of type τ of a (k−1)-set of type σ.

*Proof.* The constraints are preserved by H, since H commutes with g and with complement. They are
also preserved by permutations of colors that commute with γ. Averaging a solution over both gives
a solution with:
- every x_i H-invariant;
- the same function x on all fixed colors;
- the same function on all moved colors, which is (1 − f x)/(q a) by Σ_i x_i = 1.
Put y = f x. Conversely, given y, put x_i = y/f on fixed colors and (1 − y)/(qa) on moved colors.
The moved-color equations hold because Σ_τ b(σ, τ) = k+1 and qa + f = k+1. The other conditions
are immediate. ∎

## 4. Computations at k = 16

| type (Corollary 6.2) | fractional program (Prop. 3) | integer type counts, congruences mod q, 2q |
|---|---|---|
| q = 2, 15 + 2 fixed, f = 1 (control) | infeasible; feasible without the forced zeros | — |
| q = 3, 10 three-cycles + 2, f = 2 | feasible, exact rational | feasible, exact integer check |
| q = 5, 6 five-cycles + 2, f = 2 | feasible, exact rational | feasible, exact integer check |
| q = 7, 4 seven-cycles + 4, f = 3 | feasible (floating point, residual 2·10⁻¹⁰) | RESULT_Q7 |
| q = 17, cyclic, f = 0 | feasible: x ≡ 1/17 (proved) | — |

The control reproduces note 1 and Corollary 12.5. The q = 2 program is infeasible at k = 6, 8 and 16;
without the forced zeros it stays infeasible at k = 6 (k ≡ 2 mod 4, Corollary 12.5) but becomes
feasible at k = 8 and k = 16. In the integer program each color class has its own counts. A fixed
class has counts divisible by q off the invariant types, and by 2q on self-complementary types
(⟨g, complement⟩-orbits have size 2q by Corollary 2). A moved class has even counts on
self-complementary types. The classes of one γ-cycle have equal counts. The integer solutions are
type counts only, not designs; the notes' Section 9 already found such programs feasible without
complement.

Wider scan (q = 3, 2 fixed points, k ≡ 4 mod 6): the fractional program has a unique solution once
y(invariant) = 1 (free dimension 1). Its exact solution lies in [0, 1], with y = 0 exactly on the
forced types, for k = 4, 10, 16, 22, 28, 40, 76. For 82 ≤ k ≤ 100, HiGHS reports infeasible, but
the system has condition number 10^14 to 10^17. A least-squares solve gives min y ≈ 0 and max y ≈ 1
with residual 10⁻¹³, so I read these as numerical artefacts, not obstructions (not settled exactly;
EXACT82).

## 5. Files and commands (Computed)

Directory ``:
- `scripts/odd_frac_lp.py k q m e a f [noC] [noF] [noexact]`: the program of Proposition 3, solved with HiGHS
  and then re-solved and checked exactly in rationals. Outputs used above:
  - `16 3 10 2 5 2`: status 0, exact_check True, 51 fractional types;
  - `16 5 6 2 3 2`: status 0, exact_check True, 420 fractional types;
  - `16 7 4 4 2 3 noexact`: status 0, residual 1.8e−10;
  - `16 2 15 2 8 1`: status 2 (infeasible); with `noF`: feasible, exact;
  - `8 2 7 2 4 1`: infeasible.
- `scripts/odd_type_lp.py k q m e a f int`: the integer program with separate classes and the congruences; the
  integer solution is rounded and checked exactly. Outputs:
  - `16 3 10 2 5 2 int`: exact integer check PASSED;
  - `16 5 6 2 3 2 int`: PASSED;
  - `16 7 4 4 2 3 int`: RESULT_Q7.
- `scripts/odd_check_odd.py` (a few seconds) checks:
  - Lemma 1 by brute force;
  - the type data of `frac_lp.build` (supersets, complements, intersections, invariance) against
    brute force on 7 small cases;
  - the type equations and complement equality on real designs: S(3,4,8) with an automorphism of
    order 3, and S(5,6,12) with automorphisms of orders 5 and 3 from PSL(2,11);
  - the P(2) coloring with its order-3 symmetries.

  Output ends `all checks passed` and `P(2): 48 pairs ... all with moved colors`.
- `scripts/odd_exact_q3.py`, `scripts/odd_q3_identity.py`, `scripts/odd_scan_q3.py`: Section 1's q = 3 identity and Section 4's scan.

## 6. What could still work (Speculation)

- *Integrality below the type level.* The orbit types of H lose the information that C_i is only
  g-invariant. Congruences on finer orbit counts, such as Theorem 6.1(3) for every g-invariant T, and
  parities like Proposition 10.1, are not linear certificates in the sense of Section 3. They are the
  only remaining handle, and Section 14 of the notes already tested them at derived levels (all in
  the span). The top level has 6·10⁸ blocks, out of reach for lattice tests.
- *Several symmetries at once.* For a group with elements of orders 3, 5 and 7 (|G| dividing 105),
  the joint program uses the centralizer of the whole group, which is smaller, and has more forced
  zeros. Not computed. Each cyclic subgroup alone passes, but that does not decide the joint case.
- *Even-length cycles are what the trick needs.* For k ≡ 2 (mod 4) the fixed-point-free involutions
  survive and fix every color (Theorem 15.2). Lemma 1 does not apply to them, and Proposition 12.3 is
  their only identity (free dimension 1, Corollary 12.4).

Dead ends recorded: complement relations through other structures in the cyclic case (top versus
bottom levels) reproduce item 2 of Proposition 13.1. HiGHS on the full integer program for q = 7
(24k variables) is slow; see RESULT_Q7.
