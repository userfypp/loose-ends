# Erdős #835: structural research notes

**Status:** Work in progress, 4 December 2026. Written proofs below have not been formalized in Lean. No further value of k is excluded; no claim of novelty is made. Prepared with ChatGPT assistance.

## Setup and a useful cancellation identity

Assume P(k), with k >= 2. Write X = [2k], and let C_i be the family of k-sets of color i. As in `paper.tex`, every (k-1)-set belongs to exactly one block of each C_i. For any s-set T with s < k, double-count the (k-1)-sets containing T inside blocks of color i. Each such block contains k-s of these (k-1)-sets. Consequently the number of blocks containing T is independent of i and equals

$$\lambda_s=\frac{\binom{2k-s}{k-1-s}}{k-s}=\frac{\binom{2k-s}{k-s}}{k+1}.$$

The second equality follows from the factorial formula for binomial coefficients. In particular the total over all colors is (k+1) times this count.

Call a real function f on the k-sets balanced if its sum over the k-sets containing any (k-1)-set is zero. It then has zero sum over the k-sets containing any proper subset T of a k-set: sum the equations for all (k-1)-sets containing T and divide by k-|T|. For a fixed k-set A and T contained in A, inclusion-exclusion now gives

$$\sum_{B:\,A\cap B=T}f(B)=\sum_{T\subseteq R\subseteq A}(-1)^{|R|-|T|}\sum_{B\supseteq R}f(B)=(-1)^{k-|T|}f(A).$$

Only R=A survives. The first equality follows by expanding the requirement that B avoid each element of A outside T. This identity is used three ways below.

## 1. Complement symmetry and odd-graph covers

Take f(B) = 1 if B has color i, and 0 otherwise, minus 1/(k+1). This function is balanced since each (k-1)-set has one extension of color i among k+1 extensions. With T empty, the identity gives f(A^c)=(-1)^k f(A). For odd k >= 3, taking A of color i makes f(A^c)=-k/(k+1), impossible. For even k, the equality implies c(A^c)=c(A). Complement symmetry was already reported in the problem forum; the argument here is an elementary alternative proof, not a novelty claim.

Fix x in X. Define O_k as the graph on (k-1)-subsets of X minus x, with adjacency when disjoint. It is k-regular. For k >= 2, two distinct vertices have a common neighbor exactly when their intersection has size k-2: a common neighbor exists precisely when the complement of their union has at least k-1 elements.

For even k, P(k) is equivalent to a proper (k+1)-coloring of the square O_k^2, which joins vertices at distance one or two. In the forward direction, color U by c(U union {x}). A distance-two pair shares k-2 elements and its lifted pair shares k-1. For a disjoint pair U,V, the lifted U and the complement of the lifted V share k-1 elements; complement symmetry gives distinct colors. Conversely, assign to each k-set containing x the color of its (k-1)-set after deleting x, and to each other k-set the color of its complement. Adjacent k-sets both containing x give distance-two pairs; those both avoiding x reduce to that case by complementing; those on opposite sides give disjoint (k-1)-sets. This proves the equivalence. In fact the reverse implication works for any k >= 2.

Equivalently, O_k admits a locally bijective graph homomorphism to K_(k+1): each closed neighborhood is rainbow, and every vertex has exactly one neighbor of each other color. Edges between any two color classes form a perfect matching. The link between individual perfect codes in odd graphs and Steiner systems is classical; the simultaneous partition condition is the point of this formulation.

## 2. Obstruction to point permutations preserving every color

**Proposition.** Suppose P(k) holds, k >= 2, and a nonidentity permutation of X of prime order q preserves every color individually. Then q divides k and q divides (k/q + 1).

**Proof.** Write the permutation as m >= 1 cycles of length q and f fixed points, so mq+f=2k. A set consisting of full cycles, fixed points and one nonempty proper consecutive segment of a q-cycle is moved by exchanging precisely one element. Such a k-set cannot exist, because adjacent k-sets have different colors.

If f > 0, consider the possible number s of selected fixed points, in the interval max(0,k-mq+1) <= s <= min(f,k-1). This interval contains at least two consecutive integers: if mq <= k, its lower endpoint is k-mq+1 and upper endpoint k-1 (since f >= k), giving mq-1 integers, which is at least two except mq=2. In that exceptional case the interval is a singleton, s=k-1, and k-s=1 is not divisible by q=2. If mq > k, the lower endpoint is zero and the upper endpoint is at least one. Thus in every case an s can be chosen with 1 <= k-s <= mq-1 and q not dividing k-s. Write k-s=aq+r, 0<r<q; take a full cycles and a segment of length r in another cycle, plus s fixed points. This is the forbidden set. Hence f=0.

If q does not divide k, the same full-cycle and partial-cycle construction with s=0 is forbidden. Therefore q divides k.

Choose U invariant, consisting of k/q-1 full cycles (so |U|=k-q). Every color has exactly lambda_(k-q) blocks containing U. Each orbit of such blocks under the permutation has size 1 or q, and is monochromatic. The invariant blocks are obtained by adding one of the k/q+1 unused cycles to U. This is fewer than k+1, so at least one color contains no invariant block. For that color lambda_(k-q) is a multiple of q. Equality of the counts across all colors then implies the number of invariant blocks of each color is a multiple of q. Summing gives q | (k/q+1), as claimed.

For k=16, q=2 is the only possible prime divisor and fails the second condition. Thus any hypothetical coloring for k=16 has trivial point-permutation group fixing every color. Indeed any nontrivial finite group has an element of prime order (take a suitable power of any nonidentity element). This does not exclude color-permuting symmetries or asymmetric solutions. More generally, if every prime divisor of k fails the condition, the same conclusion holds. In particular, q^2 cannot divide k for an allowed q.

*Lean.* `lean/color_fixing.lean` checks this section: `Erdos835.color_fixing_prime` (no fixed point, q ∣ k and q ∣ k/q + 1), `Erdos835.color_fixing_trivial` (the general conclusion) and `Erdos835.color_fixing_k16`. In the first part the formal proof picks the k-set explicitly: a whole cycles, s fixed points and a segment of length r of a further cycle, with t = k − s equal to min(k, mq − 1) or one less, whichever is not divisible by q. In the counting step it shows directly that the invariant blocks containing U correspond to the k/q + 1 cycles outside U, by a disjoint-cover argument.

## 3. Two-color components

**Proposition.** In any valid coloring, every connected component H of the subgraph induced by any two colors i,j has at least 2^k vertices, and contains equally many vertices of the two colors. For even k it is closed under complementation.

**Proof.** Define f=+1 on vertices of color i in H, -1 on vertices of color j in H, and zero elsewhere. For each (k-1)-set U the two extensions of colors i,j are adjacent, hence either both in H or neither in H. Thus f is balanced. Taking a vertex A of H, the cancellation identity above proves that each of the 2^k disjoint classes of k-sets specified by A intersection B=T has nonzero signed sum, so each contains a vertex of H. For T empty the identity implies f(A^c)=(-1)^k f(A), proving complement closure and preservation of color when k is even. Summing f over all vertices gives zero by the balance identity for the empty proper subset, proving equality of the two parts.

This is a form of a standard minimum-volume bound for Steiner trades. A potential next step is to use compatibility of these trades for three or more colors; the component bound alone does not force a contradiction for k >= 16.

## 4. Audit and prior work

- The main reduction in `paper.tex` is sound. The nonexistence of S(4,5,15) and S(4,5,17) enters the Lean theorems as explicit external hypotheses, not as verified computations. No independent Lean build was performed for these notes.
- The remark on k=4 in `paper.tex` should say **one** derivation, not two: S(3,4,8) derives to S(2,3,7). A second derivation gives S(1,2,6). This does not affect the main theorem. The paper and its PDF are left unchanged pending a synchronized rebuild.
- [Problem statement](https://www.erdosproblems.com/835), [forum](https://www.erdosproblems.com/forum/thread/835), [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/835.lean), [Ma–Tang note](https://github.com/QuanyuTang/erdos-problem-835/blob/main/On_Problem_835.pdf).
- The [literature summary](https://erdosproblems.ai/wiki/problems/set_systems/E0835) records a 31 December 2025 constant-weight-code comment covering k=10,12 and a 21 May 2026 forum comment giving the same derived-design reduction; these predate the 26 November formal-conjectures PR. The same summary records complement symmetry in March and May 2026 and symmetry-based searches in September 2026. The direct forum could not be opened during this check; the dates are secondary-source attributions and should be checked against the original before updating the publication's priority claims.
- A broader prior-work search for the specific symmetry proposition remains incomplete. The present notes should not be advertised as original results until that search is finished.

## 5. Checks (Sections 1–3)

Run `python3 problems/erdos_0835/scripts/check_structural.py`. The script tests the balanced-function identity on the valid k=2 coloring and on elementary signed trades, checks the cycle-count obstruction for small parameters, and rejects deliberately incorrect variants. It does not search for colorings at k=16 or prove nonexistence at any new k.

# Part II: symmetries, large sets of quadruple systems, dead ends (5 December 2026)

**Status:** written proofs, not formalized in Lean; computations in `scripts/check_symmetry.py` and `scripts/cyclic_large_set.py`. No new value of k is excluded. Prepared with Claude (Anthropic).

## 6. Color-permuting symmetries

Section 2 treats point permutations that fix every color. Here a *symmetry* of a coloring c with P(k) is a point permutation g for which some color permutation γ satisfies c(gA) = γ(c(A)) for every k-set A. Since c is onto, γ is unique, and g ↦ γ is a homomorphism φ from the symmetry group G to Sym(k+1). Its kernel consists of the color-fixing symmetries.

**Theorem 6.1.** Let g be a symmetry of prime order q, with m cycles of length q and e fixed points on [2k] (mq + e = 2k), and let γ have a cycles of length q and f fixed colors (aq + f = k+1).

1. Every g-invariant (k+1)-set K consists of exactly a cycles of g and f fixed points of g.
2. If a = 0, then q divides k and k/q + 1 (Proposition 2).
3. Let T be a g-invariant s-set, s ≤ k−1, and let I(T) be the number of g-invariant k-sets containing T. Then I(T) ≡ f·λ_s (mod q) and I(T) ≥ f·r_s, where λ_s = C(2k−s, k−s)/(k+1) and r_s is the residue of λ_s mod q. If f = 0, there is no g-invariant k-set.

*Proof.* (1) The map π_K(x) = c(K∖{x}) is a bijection from K to the colors (property P). For invariant K, π_K(gx) = c(g(K∖{x})) = γ(π_K(x)), so g restricted to K and γ are conjugate permutations. (2) is Proposition 2. (3) A g-invariant k-set A satisfies c(A) = γ(c(A)), so its color is γ-fixed; if f = 0 there is none. For a γ-fixed color i, the class C_i is g-invariant, and so is the family of its λ_s blocks containing T. Its g-orbits have size 1 or q, so the number of invariant blocks of color i containing T is ≡ λ_s (mod q), and being nonnegative it is at least r_s. Summing over the f fixed colors gives the claim. ∎

Conditions (1)–(3) depend only on (q, m, e, a, f). `scripts/check_symmetry.py` lists the types that pass them for every candidate k ≤ 60. It also checks them on all prime-order symmetries of the k = 2 coloring, and checks (3) for single invariant designs on all prime-order automorphisms of S(3,4,8), with a deliberately wrong λ as a negative control.

**Corollary 6.2 (k = 16).** A symmetry of prime order q of a coloring with P(16) has one of the following types (points; colors):

| q | points | colors |
|:-:|---|---|
| 2 | 15 transpositions, 2 fixed | 8 transpositions, 1 fixed |
| 2 | 16 transpositions | a transpositions, 17−2a fixed, 4 ≤ a ≤ 8 (excluded by Corollary 15.3) |
| 3 | 10 three-cycles, 2 fixed | 5 three-cycles, 2 fixed |
| 5 | 6 five-cycles, 2 fixed | 3 five-cycles, 2 fixed |
| 7 | 4 seven-cycles, 4 fixed | 2 seven-cycles, 3 fixed |
| 17 | one 17-cycle, 15 fixed | one 17-cycle |

In particular q ∉ {11, 13, 19, 23, 29, 31}. (`lean/prime_order.lean` checks Theorem 6.1(3) as `Erdos835.invariant_blocks_modEq`, and the cases q = 11 and q = 13 as `Erdos835.no_symmetry_order_eleven` and `Erdos835.no_symmetry_order_thirteen`. Like Theorem 6.1(1), these proofs use invariant (k+1)-sets made of one cycle and fixed points.) For q ≥ 19 this is the observation recorded in the [veljjanoski/erdos835](https://github.com/veljjanoski/erdos835) repository (γ must be trivial, and then Proposition 2 applies). `Erdos835.no_symmetry_large_prime` (`lean/fixed_bound.lean`) checks this for every k ≥ 2 and prime q > k + 1, and `Erdos835.prime_order_k16` combines it with the cases 11 and 13: at k = 16 a nontrivial symmetry of prime order q has q ∈ {2, 3, 5, 7, 17}. `Erdos835.fixed_points_le_k16` checks that such a symmetry fixes at most 15 points. `Erdos835.prime_types_k16` (`lean/types.lean`) checks the whole table: Theorem 6.1, including (3) and the congruence f ≡ k + 1 (mod q), is proved for every k as `Erdos835.prime_symmetry_admissible`, and the table follows by kernel computation. For q = 11 and 13 the new input is (3): for instance, an element with two 11-cycles and 10 fixed points must act on colors with one 11-cycle and 6 fixed colors, and then a set T of 5 fixed points lies in only 2 invariant 16-sets, while each of the 6 fixed colors needs at least λ_5 mod 11 = 4 of them.

**Corollary 6.3 (k = 16).** Let G be the symmetry group of a coloring with P(16).

1. φ is injective, so G embeds in Sym(17). (Its kernel has no element of prime order by Proposition 2.)
2. Element orders of G lie in {1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 17}. Each power of prime order of an element must have one of the types above; the script enumerates all joint cycle types on 32 points and 17 colors, up to order 210 (the maximum order of an element of Sym(17)).
3. The Sylow 3-, 5- and 7-subgroups of G have order at most 3, 5, 7. There is no element of order 9, 25 or 49, and Z_q × Z_q is impossible because Burnside's orbit count on colors gives (17 + (q²−1)·f_q)/q² ∉ ℤ, with f_3 = 2, f_5 = 2, f_7 = 3.
4. If 17 divides |G|, then G is cyclic of order 17 or dihedral of order 34.

*Proof of 4.* Let P = ⟨g⟩ be a Sylow 17-subgroup; g is a 17-cycle on a set O of points and fixes the other 15 points F. On colors g is a 17-cycle, whose centralizer in Sym(17) is ⟨g⟩, so C_G(P) = P and N_G(P)/P embeds in Aut(P), cyclic of order 16. If |N_G(P)/P| ≥ 4, a complement contains an element u of order 4 that acts on O ≅ ℤ/17 as x ↦ ax + b with a of order 4, which fixes one point of O; but by item 2 every element of order 4 has 8 cycles of length 4 on points. Hence |N_G(P)| ∈ {17, 34}. It remains to show P ⊴ G. Let Ω be the G-orbit containing O.
If Ω = O, all conjugates of P have support O and fix F pointwise, so the normal closure M of P acts faithfully on O. If P were not normal, M would be a transitive group of prime degree 17 with a non-normal Sylow 17-subgroup, hence doubly transitive (Burnside), hence of even order; an involution of M fixes the 15 points of F, which no admissible involution does.
If Ω ≠ O, then |Ω| = 17 + j with 1 ≤ j ≤ 15, and G acts primitively on Ω: a block system with blocks of size b, 1 < b < |Ω|, would have g either moving 17 blocks (so |Ω| ≥ 34) or fixing every block, and then the cycle O lies in one block (so b ≥ 17 and b = |Ω|). By Jordan's theorems on primitive groups of degree p + j containing a p-cycle (they are (j+1)-transitive, and contain the alternating group if j ≥ 3; see Wielandt, *Finite Permutation Groups*, Chapter 13): for |Ω| ≥ 20 the group induced on Ω contains A_|Ω|, which is impossible because |A_20| > |Sym(17)|; for |Ω| = 19 it is 3-transitive, so 19 divides |G|, impossible in Sym(17); for |Ω| = 18 it is doubly transitive, so 9 divides |G|, contradicting item 3. ∎

So for k = 16 a symmetric coloring can only have a small group: |G| divides 2^15·3·5·7, or G is Z_17 or D_17. Section 15 sharpens this: there is no fixed-point-free involution, the element orders are 1, 2, 3, 5, 7, 14, 15 and 17, and |G| divides 210 unless G is Z_17 or D_17. The groups for which single invariant S(15,16,32) systems were searched in the veljjanoski repository (AGL(5,2), PGL(2,31), PSL(2,31), AΓL(1,32), AGL(1,32)) all contain elements of order 31, so none of them can act on a coloring even when colors are allowed to move. Kramer–Mesner searches for colorings should use the groups allowed here.

## 7. Large sets of Steiner quadruple systems

Deriving a coloring with P(k) at a (k−r)-set D gives a large set of S(r−1, r, k+r) on the complement of D (this is the second remark of `paper.tex`). For r = 4 it is a large set of Steiner quadruple systems of order k+4. According to Etzion and Zhou ([arXiv:1912.04489](https://arxiv.org/abs/1912.04489), 2019), no nontrivial large set of Steiner quadruple systems has been constructed for any order, although they exist for all large admissible orders by a probabilistic argument. Hence:

**Remark 7.1.** A coloring with P(k) for any k ≥ 4 contains a large set of SQS(k+4) inside every (k+4)-subset of [2k] (in complement form). A positive answer at k = 16 or k = 18 would therefore also produce the first explicit large set of SQS(20) or SQS(22); a proof that no large set of SQS(20) exists would rule out k = 16.

**Remark 7.2 (cyclic case).** Suppose the coloring at k = 16 has a symmetry g of order 17, a 17-cycle on O ≅ ℤ/17 with fixed set F. Relabel colors so that γ(j) = j+1. Deriving at a 12-subset D of F gives a large set of SQS(20) on O ∪ (F∖D) whose 17 members are the translates S_0 + j. So S_0 is an SQS(20) that meets every ℤ/17-orbit of 4-sets exactly once: a *cyclic* large set. For a D_17 group the involution can be taken as x ↦ −x on O, acting on F with 7 transpositions and one fixed point (by Corollary 6.2); choosing D as six of those transpositions makes S_0 invariant under it as well. In detail: the color action is a homomorphism, so the involution σ acts on colors by some δ with δγδ⁻¹ = γ⁻¹, that is δ(j) = c − j; this fixes exactly one color, which we relabel 0 (keeping γ(j) = j+1). On O, σ fixes one point, which we take as 0, and σ(x+1) = σ(x) − 1 gives σ(x) = −x. If D is a union of six transpositions of σ in F, then σ preserves the derived large set and maps S_j to S_{−j}; in particular σ(S_0) = S_0. The remaining three points of F are the fixed point of σ and one transposition.

The same derivation at r = 3 needs a cyclic large set of STS(19) with ℤ/17 and 2 fixed points. One exists: `scripts/cyclic_large_set.py` contains a base system found by exact cover (`scripts/dlx.c`) and verifies it. So the first open level of the cyclic case is the cyclic LSQS(20). Our exact-cover solver is too weak there (it does not find even a plain SQS(16) in a minute); the instance (`python3 cyclic_large_set.py emit 3 20 17`, 1425 items and 4845 options) is meant for a SAT solver. The D_17-invariant variant (1425 items, 1973 options, one option per orbit of the involution) also gave no answer in 25 minutes of `dlx.c`. An unsatisfiable answer would exclude every coloring at k = 16 with a symmetry of order 17; a solution would be the first known large set of SQS of any order.

**SAT attempts (5 December 2026).** An Astra agent, run by the maintainer, encoded both variants as CNF (each triple and each orbit covered exactly once): the D_17-invariant one with 1973 variables and 65442 clauses, the general one with 4845 variables and 194136 clauses. CaDiCaL 3.1.0 and Kissat returned UNKNOWN on both. For the invariant variant it reduced, up to multiplication by units of ℤ/17, the choice of the 57 blocks through the fixed point to 2071 cases and audited the list with CaDiCaL. It also gave two DRAT refutations, checked with `drat-trim`, of strengthened variants: an invariant solution has 2-rank 19, and the stabilizer of the fixed point has order exactly 2. These files are not in the repository. We ran CaDiCaL 1.7.3 on case 0 of the 2071 for 25 minutes: UNKNOWN. Cubing case 0 further on the exactly-one constraint with fewest live options gives 7, 37 and 175 subcubes at depths 1, 2 and 3. None was decided within 20,000 conflicts. Without a structural reduction, deciding the invariant variant this way is beyond a single machine. The 2071 cases are independent, so the computation can be distributed.

**Theorem 7.3 (computer-assisted).** There is no SQS(20) S_0 on ℤ/17 ∪ {∞_0, ∞_1, ∞_2} that meets every ℤ/17-orbit of 4-sets exactly once and is invariant under x ↦ −x, ∞_0 ↦ ∞_0, ∞_1 ↔ ∞_2. Consequently, no coloring with P(16) has a symmetry group containing a dihedral group D_17 (an element of order 17 and an involution inverting it); by Corollary 6.3, a coloring with a symmetry of order 17 has symmetry group exactly ℤ_17.

*Method* (`scripts/d17_lsqs20.py`, with the exact-cover solver `scripts/xc.c`). Write the problem as an exact cover: items are the 1140 triples and the 285 orbits, options are the orbits {B, σB} of the involution on 4-sets. The search runs in three steps.
1. Enumerate all choices of the blocks through ∞_0: cover each item containing ∞_0 exactly once and every other item at most once. This gives 33,136 solutions. Multiplication by units of ℤ/17 maps the problem to itself and commutes with σ, so one representative per class is enough: 2071 classes.
2. For each class, enumerate all choices of the blocks through ∞_1. Their mirror images are the blocks through ∞_2. Each item containing ∞_1 is covered exactly once, every other item at most once.
3. For each result, solve the exact cover of all remaining items, which are the 560 triples of ℤ/17 and the 140 orbits of 4-subsets of ℤ/17.

Steps 1 and 2 relax the full problem, so every solution passes through them; step 3 is the full problem. The search is exhaustive. Step 2 is the expensive part: 7.5·10⁷ to 1.0·10⁸ search nodes per class (about one minute), with 1 to 18 results (median 7). Step 3 then fails within a few nodes in the cases we inspected.

*Checks.*
- **Solver.** `xc` reproduces known counts: n-queens for n ≤ 10, which uses secondary items; perfect matchings of K_{2m}; the 30 STS(7) and 840 STS(9) on fixed points.
- **Positive controls.** One level down, the same pipeline finds the D_17-invariant and the cyclic large sets of STS(19), which exist.
- **Agreement with Astra's list.** Step 1 gives exactly the same 2071 classes as Astra's independent enumeration.
- **CaDiCaL agreement.** For 55 classes, a separate implementation (enumerate the blocks through ∞_1, then CaDiCaL on Astra's CNF, plus a second exact cover of the finite part) also found no completion.
- **Single-run check.** For one class, one exact cover of the whole remaining problem, without the split, has no solution after about 9·10⁷ nodes.

**Smaller orders.** The same search, and independently CaDiCaL, find no cyclic large set of SQS(10) (ℤ/7 + 3 fixed points) or of SQS(14) (ℤ/11 + 3), with or without the reflection. They also find no reflection-invariant cyclic large set of SQS(16) (ℤ/13 + 3); there the search already fails at step 1. The plain cyclic case of order 16 was settled by K. T. Phelps, *Cyclic large sets of Steiner triple systems of order 15*, Math. Comp. 55 (1990), 821–824 (https://www.ams.org/journals/mcom/1990-55-192/S0025-5718-1990-1035942-1): according to its abstract (we could not access the full text), there is no large set of SQS(16) with an automorphism consisting of three fixed points and a 13-cycle. The search of Theorem 7.3 without the reflection confirms this independently in about 20 minutes: 79,248 choices of the blocks through ∞_0 in 6608 classes under multipliers, 25,979 extensions through ∞_1, no completion (`python3 scripts/d17_lsqs20.py small`). This is the only plain cyclic case where the method is fast enough; for order 20 see Section 9. We did not find orders 10 and 14 in the literature and do not claim that they are new. They are calibration, not evidence about larger orders.

**Status of the run.** The run finished on 6 December 2026. `python3 d17_lsqs20.py summary` reports all 2071 classes. Step 2 produced 15,553 extensions in total and step 3 completed none of them. Step 2 took 178,773,123,125 (about 1.8·10¹¹) search nodes in total, on four workers over about 8.5 hours (5 December 2026, 15:40 to 00:02 UTC). The per-class results are in `scripts/d17_results.txt`: class, number of step-2 extensions, number of completions (always 0), nodes. The 55 classes of the independent CaDiCaL check agree with the run (no completion).

## 8. Related literature: squares of Kneser graphs

Section 1 shows that, for even k, P(k) holds if and only if the square of the odd graph O_k, that is K²(2k−1, k−1), has chromatic number k+1, its clique number. The chromatic number of K²(2m+1, m) has been studied without reference to Erdős #835: Kim and Nakprasit (Graphs Combin. 20, 2004), Chen, Lih and Wu (Discrete Appl. Math. 157, 2009), Kim and Park (Discrete Math. 315, 2014; [arXiv:1305.2567](https://arxiv.org/abs/1305.2567)). Known values include χ(K²(7,3)) = 6 and χ(K²(9,4)) = 11. The reverse construction of Section 1 works for any number of colors, so χ(J(2k,k)) ≤ χ(K²(2k−1, k−1)) for every k ≥ 2; with χ(K²(7,3)) = 6 this agrees with χ(J(8,4)) = 6 (computed in the veljjanoski repository). Erdős #835 asks whether χ(K²(2m+1, m)) = m+2 for some odd m ≥ 3.

## 9. Approaches tried in this session that give nothing

- **Recursive Johnson bounds.** The bound A(n,4,w) ≤ min(⌊n/w · A(n−1,4,w−1)⌋, ⌊n/(n−w) · A(n−1,4,w)⌋), seeded with the exact values of A(n,4,3) and A(n,4,4) (the latter equals the Johnson bound J(n,4,4) for every n, by Hanani, Brouwer, Ji and Bao–Ji, [arXiv:1401.2022](https://arxiv.org/abs/1401.2022)) and with A(15,4,5) ≤ 272 and A(17,4,5) ≤ 475 (no S(4,5,15), no S(4,5,17)), excludes exactly k = 10 and 12 among even k ≤ 70 with k+1 prime. The recursion is very sensitive to its seeds: lowering every A(n,4,4) by 1 would exclude all k ≥ 4, but the true values leave no room. The reason is that along the derived chain every bound is attained with equality: P(k) forces A(k+4,4,5) to equal its Johnson bound (912 for k = 16, the residual of an S(4,5,21)), so an improvement by one of the upper bound on A(20,4,5) would exclude k = 16; no such improvement is known: A(20,4,5) ≤ 911 would already rule out an S(4,5,21), the smallest order for which the existence of a Steiner system S(4,5,v) is open. Brouwer's table of constant weight codes (https://aeb.win.tue.nl/codes/Andw.html, read 5 December 2026) gives only lower bounds for d = 4: A(20,4,5) ≥ 876, A(26,4,5) ≥ 2822, A(24,4,7) ≥ 15656, all below the values a coloring would force. A secondary source attributes to the forum a check up to k = 500 leaving only k ∈ {16, 112, 256, 268}; we could not reproduce it.
- **Covering invariants.** A coloring is a covering map O_k → K_{k+1}. Coverings force spectral containment and a surjection of Jacobians Jac(O_k) → Jac(K_{k+1}) ≅ (ℤ/(k+1))^{k−1}. Both hold automatically: −1 is an eigenvalue of O_k, and the Laplacian eigenvalue k+1 has multiplicity C(2k−1,k−1) − C(2k−1,k−2) ≥ k.
- **Latin-square signs.** Around each k-set A the colors of A∖{s}∪{y} form a Latin square L_A of order k, and L_{A^c} is the transpose of L_A. Every global product of row, column or symbol signs that we tried pairs A with A^c and cancels. A universal sign for one-factorizations is false (also observed in [issue 236 of 1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/issues/236)).
- **First-moment heuristics.** The expected number of S(k−1,k,2k) in an independent model is e^{−Θ(N)}, but the same estimate is tiny at k = 4 and k = 6, where S(3,4,8) and S(5,6,12) exist. It is not evidence.
- **Exact cover without a SAT solver.** See Section 7.
- **First moments of translations.** In a cyclic large set, write each block as a fixed orbit representative plus an unknown translation t_ρ ∈ ℤ/17. Each orbit of 3-sets is covered by all 17 translates, which gives a linear equation over 𝔽_17. The system has full rank for cyclic LSQS(20) (67 equations, 285 unknowns), for cyclic LSTS(19), and for the ℤ/7 analogues, so it gives no condition. Higher power sums give nonlinear equations that we did not pursue.
- **Intersection numbers.** For a block B of an S(k−1, k, 2k), the numbers of blocks meeting B in i points are determined by Mendelsohn's equations. They are nonnegative integers for every even k ≤ 78 with k+1 prime; we cross-checked them against S(3,4,8) and S(5,6,12).
- **Integer relaxation of the cyclic case.** After unit propagation, the all-ones vector lies in the integer lattice spanned by the options for cyclic LSQS(10), LSQS(14) and LSQS(16) without reflection, so no modular certificate of Section 10's kind exists there. The same holds for the dihedral systems with P ≡ ±1 (mod 8). In particular the D_17-invariant system of Theorem 7.3 has no linear certificate: after propagation (1464 options, 1200 items) the all-ones vector is in the span over ℤ/2⁶, ℤ/3⁴ and ℤ/p for 5 ≤ p ≤ 17 (`scripts/local_lattice.py`). The ranks drop only mod 2 (487) and mod 3 (551) from 559, and the 2- and 3-parts contain the all-ones vector as well. So Theorem 7.3 needs the search. The plain cyclic LSQS(20), without reflection, has none either (4845 options, 1425 items, rank 1357): the all-ones vector is in the span over ℤ/2⁴, ℤ/3³ and ℤ/5 (computed with the routine of `scripts/local_lattice.py`, not part of that script because it takes about 20 minutes). For the dihedral LSQS(26) and LSQS(34) (P = 23, 31, both ≡ 7 mod 8, the next cases after P = 17 that Corollary 10.2 leaves open) the all-ones vector is in the span mod 2 and mod 3, and for LSQS(26) also over ℤ/2³ and ℤ/3². So at these orders the parity obstruction of Section 10 has no analogue at the quadruple level.
- **Exhaustive search of the plain cyclic case.** Without the reflection, the first step of Theorem 7.3 (blocks through ∞_0) amounts to listing all cyclic LSTS(19) on ℤ/17 ∪ {∞_1, ∞_2}. Knuth's random-probe estimator (`./xc estimate`, `python3 scripts/d17_lsqs20.py estimate`) puts the dancing-links tree for that exact cover at about 3.9·10¹⁷ nodes (three runs of 10⁶ probes: 3.93, 3.88, 3.92·10¹⁷) and the number of cyclic LSTS(19) at a few times 10¹⁰ (3.0, 7.1, 8.1·10¹⁰, each with a standard error of the same size). Dividing by the 17·16·2 symmetries (translations, multipliers, swapping ∞_1 and ∞_2) leaves about 10⁸ classes, each to be extended as in step 2. These are heuristic estimates, but even a factor 10³ off they are far beyond a single machine (about 1.6·10⁶ nodes per second). For calibration, the estimator gives 840 for STS(9), 3.0·10⁴ ± 0.2·10⁴ for the 33,136 solutions of step 1 of Theorem 7.3, and 2.2·10¹⁴ nodes for the D_17-invariant problem solved in one piece, against about 2·10¹¹ for the split used in Theorem 7.3. So the case G = ℤ_17 at k = 16 is not reachable by this method.
- **Multipliers of order 3.** Proposition 10.1 has no analogue for a symmetry x ↦ wx with w of order 3 mod P fixing both extra points: such cyclic LSTS(P+2) exist for P = 7, 13, 19 (`scripts/dihedral_parity.py`) and for P = 31.
- **Theorem 7.3 at the next order.** For k = 22 (P = 23 ≡ 7 mod 8, so Corollary 10.2 allows D_23) the same reduction gives a D_23-invariant cyclic LSQS(26) on ℤ/23 ∪ {∞_0, ∞_1, ∞_2}. Knuth's estimator puts its step 1 at about 2·10¹⁵ nodes and 3–6·10¹¹ solutions (two runs of 10⁵ probes), against 5·10⁶ nodes and 3·10⁴ solutions for P = 17 (true value 33,136). Even after dividing by the 22 multipliers this is out of reach, so the method does not extend. (Corollary 12.2 later excluded D_23 at k = 22 without search, since 22 ≡ 2 mod 4; the next case Corollaries 10.2 and 12.2 leave open after k = 16 is D_41 at k = 40.)
- **Plain SAT on the 2071 dihedral cases.** A random sample of 32 cases, at 180 seconds each with CaDiCaL 1.7.3, returned UNKNOWN in every case. The exact-cover split of Theorem 7.3 decides each case in about a minute.
- **Block-schematic designs.** By Delsarte, a t-design with s distinct block intersection sizes and t ≥ 2s − 2 is block-schematic, and Yoshizawa classified the block-schematic S(t, t+1, v): only t = 2, and v = 8, 11, 12 for t = 3, 4, 5 (M. Yoshizawa, *On block schematic Steiner systems S(t, t+1, v)*, Canad. J. Math.; known to us only from a search-result summary, https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5C56F07826C9EE3F722C2D67BCF7BEEC/S0008414X00034878a.pdf). The intersection numbers of an S(k−1, k, 2k) are determined (item "Intersection numbers" above). They are positive exactly for the sizes 0, 2, 3, …, k−2 (checked for k ≤ 46 with k+1 prime), so s = k−2 > (t+2)/2 = (k+1)/2 for k ≥ 6. Hence Delsarte's criterion cannot show that the design is block-schematic, and Yoshizawa's classification gives nothing.
- **Integrality of profile counts.** For a fixed partition of the 2k points, the numbers of blocks of an S(k−1, k, 2k) by intersection profile satisfy linear equations (every (k−1)-set in exactly one block) and 0 ≤ N ≤ (number of k-sets with that profile). We tested integer feasibility with CP-SAT for every partition shape with at most 1500 profiles at k = 10 (488 shapes) and at most 400 profiles at k = 16 (1475 shapes): all feasible. Since k = 10 passes although no S(9, 10, 20) exists, the test is too weak; integral designs exist whenever the divisibility conditions hold (Graver–Jurkat, Wilson), and the bounds leave room.
- **One more color at k = 10.** The 10-sets of [20] containing a fixed 5-set induce J(15, 5), so a coloring of J(20, 10) with 12 colors needs a constant weight code with A(15, 4, 5) ≥ ⌈3003/12⌉ = 251. Brouwer's table gives A(15, 4, 5) ≥ 243. An upper bound of 250 would prove χ(J(20, 10)) ≥ 13, but the Johnson bound is 273 (272 without S(4,5,15)), and we could not reach a table of current upper bounds. The other levels are weaker: J(16, 6) needs A(16,4,6) ≥ 668 against the lower bound 624. At k = 12, J(17, 5) needs A(17,4,5) ≥ 442, and A(17,4,5) ≥ 444 is known, so this route gives nothing there.
- **Quintuple systems S(4,5,21) at k = 16.** Deriving a fixed color class of a symmetry at an invariant 11-set gives an S(4,5,21) with an induced automorphism. For the types of Corollary 6.2 this is an automorphism of order 2 with one fixed point, of order 3 without fixed points, of order 5 with one fixed point, or of order 7 without fixed points. Kolotoğlu and Magliveras (J. Combin. Des. 22 (2014), doi:10.1002/jcd.21370; we saw only the abstract's statement that the full automorphism group of an S(4,5,21) has order 1, 2, 3, 4, 5, 6, 7 or 10) exclude none of these. No element of order 8, 14, 15 or 16 allowed by Corollary 6.3 leaves an invariant 11-set, so their list gives nothing here. The orbit-type counts (exact linear program and lattice, as in Section 12) are feasible for all four automorphisms. Knuth's estimator puts the exact-cover search for a ℤ_7-invariant S(4,5,21) (855 orbits of 4-sets, 2898 orbits of blocks) at about 1.6·10¹⁹ nodes, out of reach.
- **Parity of block types under a fixed-point-free involution.** For an involution-invariant S(t, t+1, 2n) with t+1 even, the polynomial method of Proposition 12.3 determines the block counts by type up to the number I of invariant blocks. The counts of non-invariant types must be even. At k = 16 and 18 this only fixes the parity of I at each derived level, and the totals over the fixed colors are consistent. It excludes nothing.
- **Plain SAT and CP-SAT for step 2 of Theorem 7.3.** Enumerating the blocks through ∞_1 for one class with CaDiCaL (blocking clauses) or OR-tools CP-SAT took over 10 minutes without finishing, against about a minute for exact cover.
- **Composite orders.** For a symmetry g of composite order n we combined the prime-order conditions on every power g^{n/q} (Corollary 6.2 at k = 16, the types left at k = 18) with two counts on a g-invariant (k+1)-set T, which exists because the color class of a fixed color is invariant: (D1) every power of g must leave an invariant (k+1)-set with the cycle type the power induces, and (D2) the blocks of the fixed color class through the (k−1)-subsets of T, grouped into g-orbits, must solve a small integer program. At k = 16 and k = 18 neither condition removed any order or any cycle type on the points that the prime-order conditions allow. Not in the repository.
- **Invariant blocks of a fixed-point-free involution at derived levels.** At k = 18, deriving an involution-invariant color class at invariant sets gives S(r−1, r, 2p) with a fixed-point-free involution. The type counts are then determined by the number I of invariant blocks, and nonnegativity gives an interval for I. At the levels below the top (r = k − 2j, p = k − j, j ≥ 1) the interval is [0, C(p, r/2)], the trivial range. At the top level it is [0, 16356] against C(18, 9) = 48620 unions of pairs, and the average per color is about 2559, so it gives no condition either (the same at k = 16).
- **Complement-closed type counts.** Every color class is closed under complement (Lemma 15.1), so for any partition of the points the number of blocks of a self-complementary profile is even and complementary profiles have equal counts. With these constraints the integer programs of the item "Integrality of profile counts" stay feasible at k = 10 for the partitions into five 4-sets, into parts of sizes 6, 6, 8, of sizes 1, 1, 1, 1, 4, 4, 4, 4, of sizes 3, 3, 3, 3, 4, 4, of sizes 10, 10 and of sizes 2, 2, 2, 2, 2, 10 (CP-SAT did not decide the partition into ten pairs within 60 seconds). For a perfect matching, the polynomial of Proposition 12.3 is symmetric in a and c, and the counts of the types with as many missed as contained pairs are even for every even I at every candidate k ≤ 112. So complement closure alone gives nothing; it matters together with a symmetry (Section 15).
- **Semidefinite bounds on the chromatic number.** P(k) is a (k+1)-coloring of O_k² (Section 1). This graph is vertex-transitive and its closed neighborhoods are cliques of size k+1, so its fractional chromatic number is k+1 exactly when a perfect code, that is an S(k−2, k−1, 2k−1), exists. Lovász-type and Delsarte-type bounds do not exceed the fractional chromatic number, so they can only go beyond k+1 by excluding that Steiner system, and its Delsarte linear program is feasible (item "Intersection numbers"). At k = 16 they would have to exclude S(14, 15, 31); no such result is known.
- **Order 11 at k = 18 by SAT.** For three 11-cycles, 3 fixed points and 8 fixed colors, deriving at one cycle and the fixed points gives an LSQS(22) on two 11-cycles with 8 ℤ₁₁-invariant members and one member whose 11 translates are the others. A direct CNF (72,325 variables, 179,151 clauses, sequential-counter encoding) was not decided by CaDiCaL in 30 minutes. The linear test of Section 14 already accepts this system.
- **Linear test for involutions at k = 18.** The quadruple-level systems of Section 14 for eighteen 2-cycles, with a = 0, 4 and 8 color transpositions (invariant sets of size 14), are in the span modulo 2, 4 and 8. Only a = 0 survives Section 15.
- **Corollary 12.5 for order 3.** At k = 18 a symmetry of order 3 with eleven 3-cycles and three fixed points x, y, z fixes exactly one color (Section 11). Every union of six parts of the partition into the eleven cycles and {x, y, z} is an invariant 18-set, so the fixed class would contain all C(12, 6) = 924 such unions, as in the proof of Corollary 12.5. We maximized, with CP-SAT, the number of unions of parts among the blocks of an S(17, 18, 36) subject only to the type equations of the partition into twelve triples. The maximum is 924, so this gives no contradiction. As a control, the same program for the partition into k pairs gives 16356 at k = 18, the bound of Proposition 12.3, and 12870 = C(16, 8) at k = 16, where Proposition 12.3 gives no bound.

## 10. Dihedral symmetries for general k: a parity obstruction

**Proposition 10.1.** Let P ≥ 5 be prime and let S be an STS(P+2) on W = ℤ/P ∪ {a, b} that meets every ℤ/P-orbit of 3-subsets of W exactly once (translations fix a and b). Suppose S is invariant under an involution s that acts on ℤ/P as x ↦ −x.
(i) s does not fix both a and b.
(ii) If s swaps a and b, then n(n−3) ≡ 0 (mod 4) for n = (P−1)/2, that is, P ≡ ±1 (mod 8).

*Proof.* The map s conjugates translation by t into translation by −t, so it permutes the orbits. If an orbit O is s-invariant, the unique block of S in O is mapped to a block of S in O, hence it is fixed by s. A translate B + t of an s-invariant set B is s-invariant only for t = 0, because −B − t = B + t forces B = B + 2t.

(i) For u ≠ v in ℤ/P, the set {a, u, v} and its image {a, −u, −v} = {a, u, v} − (u+v) lie in the same orbit. So every block of the form {a, u, v} satisfies {u, v} = {−u, −v}, that is v = −u. The block through {a, b} is {a, b, z}, and it is s-invariant for the same reason, so z = 0. Hence the blocks through a are {a, b, 0} and {a, x, −x} for x ≠ 0, and likewise for b. Then the pair {x, −x} lies in two blocks, a contradiction.

(ii) As in (i), the block through {a, b} is {a, b, 0}. For x ≠ 0, the triangle {0, x, −x} is s-invariant, so its orbit is s-invariant. The chosen block in that orbit is then s-invariant, so it is {0, x, −x} itself. These n blocks contain every pair {0, u} with u ≠ 0, so no other block contains 0.

Let N = {−1, …, −n} ⊂ ℤ/P∖{0}, and call a pair {x, y} of nonzero residues *mixed* if exactly one of x, y lies in N. There are n² mixed pairs, and each lies in exactly one block.
- **Blocks {0, x, −x}.** Each contains exactly one pair of nonzero residues, {x, −x}, and that pair is mixed. Contribution: n.
- **Blocks through a or b.** The pairs {x, y} with {a, x, y} ∈ S form a perfect matching M of the nonzero residues. The blocks through b give −M, and negation preserves mixedness. The parity of the number of mixed pairs of M equals the parity of the number of matched points that lie in N. M covers every nonzero residue once, so that number is |N| = n. Contribution: 2·#mixed(M) ≡ 2n (mod 4).
- **All other blocks.** They are triangles T in ℤ/P∖{0}. Since s has no fixed nonzero residue, they come in pairs T ≠ sT with equal numbers of mixed pairs. A triangle has |T ∩ N|·(3 − |T ∩ N|) ∈ {0, 2} mixed pairs. Contribution: ≡ 0 (mod 4).

Hence n² ≡ 3n (mod 4). ∎

Such systems exist for P = 7, 17 and 23; for P = 17 this is the base system behind Remark 7.2 at r = 3. The script `scripts/dihedral_parity.py` decides existence exhaustively for every prime P ≤ 19, in both cases, and finds agreement with the proposition. On the solutions it finds, it checks the count term by term. As a further cross-check, after unit propagation the all-ones vector lies outside the integer column lattice of the exact-cover incidence matrix exactly when P ≡ ±3 (mod 8), for the dihedral LSTS(P+2) with P = 7, 11, 13, 17, 19 and the dihedral LSQS(P+3) with P = 11, 13. We first did this with FLINT's Hermite normal form; `scripts/local_lattice.py` repeats it prime by prime (membership over ℤ/2⁶, ℤ/3⁴ and ℤ/p for 5 ≤ p ≤ 17, by Smith elimination). The obstruction is already visible mod 2, so it is a modular one of the kind the proof uses.

**Corollary 10.2.** Let k ≥ 4 be even with k+1 = P prime, and suppose a coloring with P(k) has color-permuting symmetries g of order P and σ with σgσ = g⁻¹ (for example, its symmetry group contains D_P). Then σ fixes exactly one point outside the P-cycle of g, and k ≡ 0 or 6 (mod 8).

*Proof.* Since 2P > 2k, g is one P-cycle O plus a fixed set F of k − 1 points. Its color permutation is not the identity, by Proposition 2: a segment of O together with fixed points gives a k-set A with |A ∩ gA| = k − 1. So it is a P-cycle; relabel the colors so that g acts as j ↦ j + 1. As in Remark 7.2, σ acts on O as x ↦ −x and on the colors as j ↦ −j after relabeling, and it preserves F.

For a σ-invariant set D ⊂ F with |D| = k − 3 and F∖D = {a, b}, derive the coloring at D. The color classes give STS(P+2)s S_j on O ∪ {a, b} with S_{j+1} = g(S_j), so S_0 meets every orbit of 3-sets once, and σ(S_0) = S_0.
- If σ fixes two points of F, take them as {a, b}. Proposition 10.1(i) gives a contradiction. So σ fixes at most one point of F.
- Since |F| = k − 1 is odd, σ fixes exactly one point of F, and F contains at least one transposition (a b) of σ. Taking that pair as {a, b}, Proposition 10.1(ii) gives P ≡ ±1 (mod 8), that is k ≡ 0 or 6 (mod 8). ∎

So for the candidates k ≡ 2, 4 (mod 8) (k = 18, 28, 36, 42, 52, 58, 60, 66, 82, 100, …), no coloring has a dihedral group D_{k+1} of symmetries. For k = 16 the proposition gives nothing, because the dihedral LSTS(19) exists. Excluding D_17 there needs the quadruple level, which is Theorem 7.3, proved only by computer. For k = 16, Corollary 10.2 also re-derives the involution type (one fixed point in O, one in F) that Corollary 6.2 obtained by counting. The counting conditions (C1)–(C3) of Theorem 6.1 admit this involution type (15 transpositions and 2 fixed points for k = 16, in general k−1 transpositions and 2 fixed points) for every candidate k ≤ 88, including k ≡ 2, 4 (mod 8). So Corollary 10.2 does not follow from them.

**Proposition 10.3 (reverse triple systems).** If an STS(v) has an automorphism σ of order 2 with exactly one fixed point, then v ≡ 1 or 3 (mod 8).

This is the necessary condition v ≡ 1, 3, 9, 19 (mod 24) for *reverse* Steiner triple systems (J. Doyen, Discrete Math. 1972; see also A. Rosa, Discrete Math. 1972, and L. Teirlinck, Discrete Math. 1973). The proof is the same count as in Proposition 10.1.

*Proof.* Let ∞ be the fixed point and t = (v−1)/2. For each transposition (x σx), the block through {x, σx} is fixed by σ, so its third point is ∞. Hence the blocks through ∞ are exactly the t blocks {∞, x, σx}. Choose one point of each transposition and call the pairs {x, y} ⊂ W∖{∞} with exactly one chosen point *mixed*. There are t² of them.
- **Blocks through ∞.** Each contains one such pair, {x, σx}, and it is mixed. Contribution: t.
- **Other blocks.** They are triangles T with σT ≠ T, each with 0 or 2 mixed pairs, and T and σT have equal counts. Contribution: ≡ 0 (mod 4).

Hence t² ≡ t (mod 4), so t ≡ 0, 1 (mod 4). ∎

**Corollary 10.4.** Let k ≡ 2 or 4 (mod 8) with k+1 prime. A color-permuting involution of a coloring with P(k) fixes 0 or at least k points. With Theorem 6.1, which for 16 ≤ k ≤ 60 admits only involutions with 0 or 2 fixed points, every involutory symmetry is fixed-point-free for the candidates k = 18, 28, 36, 42, 52, 58, 60.

*Proof.* Let σ fix e points with 2 ≤ e ≤ k − 2 (e is even). Its color permutation fixes some color, because k+1 is odd. Take D to be the union of e − 1 fixed points and (k − 2 − e)/2 transpositions, so |D| = k − 3 and D is σ-invariant. The complement W of D has k+3 points, and σ fixes exactly one of them. Deriving the fixed color class at D gives an STS(k+3) on W, and σ is an automorphism of it with exactly one fixed point. By Proposition 10.3, k + 3 ≡ 1 or 3 (mod 8), that is k ≡ 6 or 0 (mod 8). ∎

*Lean.* `lean/involution.lean` checks Proposition 10.3 (`Erdos835.sts_involution_one_fixed`) and Corollary 10.4 for even k (`Erdos835.involution_fixed_points`), without external hypotheses. The Lean proof uses `fixedColors_card_del` of Section 14 to find a fixed color, through an invariant (k+1)-set with one fixed point, instead of the parity of k+1.

**Corollary 10.5.** Let k ≥ 6 with k ≡ 2 or 4 (mod 8). Every involutory symmetry σ ≠ 1 of a coloring with P(k) is fixed-point-free. If k+1 is prime, no involutory symmetry normalizes a subgroup of order k+1 of Sym(2k); in particular the symmetry group contains no dihedral group D_{k+1}.

*Proof.* The number e of fixed points is even. By Corollary 10.4, e = 0 or e ≥ k. By Proposition 14.1 applied with no cycle and s = k, a symmetry g ≠ 1 of prime order fixes at most k points. With one cycle and s = k − q, it fixes exactly k points only if k = q or k = 2q; for q = 2 this means k ∈ {2, 4}. So e = 0. For the second part, an element g of order k+1 > k is one (k+1)-cycle O and k − 1 fixed points. An involution σ with σgσ⁻¹ ∈ ⟨g⟩ maps O = supp(g) onto supp(σgσ⁻¹) ⊆ O, so it acts on the odd set O and fixes a point of it. ∎

This removes the restriction k ≤ 60 of Corollary 10.4 and does not use Theorem 6.1. For D_{k+1} it gives a second proof of Corollary 10.2 for k ≡ 2, 4 (mod 8). `Erdos835.involution_fpf` and `Erdos835.no_involution_normalizing` in `lean/fixed_bound.lean` check it, with `Erdos835.fixed_points_le_prime` for the bound on fixed points.

Corollary 10.4 gives another proof of the second half of Corollary 10.2. An involution in D_{k+1} fixes one point of the (k+1)-cycle and, by the first half, exactly one point of F. So it has 2 fixed points, which Corollary 10.4 excludes for k ≡ 2, 4 (mod 8). For k = 16 neither corollary applies: reverse STS(19) and the dihedral cyclic LSTS(19) exist (`scripts/dihedral_parity.py` finds both). An SQS(20) with a fixed-point-free involution also exists: the doubling construction of SQS(20) from SQS(10) has one. So these parity arguments do not reach k = 16.


## 11. Symmetries at k = 18

For k = 18 (P = 19) Theorem 6.1 leaves the following prime-order types (`scripts/k18_symmetry.py`):

| q | points | colors |
|:-:|---|---|
| 2 | 17 transpositions, 2 fixed | 9 transpositions, 1 fixed |
| 2 | 18 transpositions | a transpositions, 19 − 2a fixed, 0 ≤ a ≤ 9 (a ≤ 8 by Corollary 12.4, a = 0 by Theorem 15.2) |
| 3 | 11 three-cycles, 3 fixed | 6 three-cycles, 1 fixed |
| 3 | 12 three-cycles | a three-cycles, 19 − 3a fixed, 4 ≤ a ≤ 6 |
| 5 | 6 five-cycles, 6 fixed | 3 five-cycles, 4 fixed (excluded by Corollary 14.2) |
| 5 | 7 five-cycles, 1 fixed | a five-cycles, 19 − 5a fixed, 1 ≤ a ≤ 3 |
| 7 | 5 seven-cycles, 1 fixed | a seven-cycles, 19 − 7a fixed, a = 1, 2 |
| 11 | 3 eleven-cycles, 3 fixed | 1 eleven-cycle, 8 fixed |
| 17 | 2 seventeen-cycles, 2 fixed | 1 seventeen-cycle, 2 fixed |
| 19 | 1 nineteen-cycle, 17 fixed | 1 nineteen-cycle |

Corollary 10.4 removes the first row, because k = 18 ≡ 2 (mod 8), and Corollary 14.2 removes the first row of order 5. The table is checked in Lean as `Erdos835.prime_types_k18`, and with Corollaries 10.4, 12.4 and 14.2 as `Erdos835.prime_types_k18'` (`lean/types.lean`): the first row, the row of order 5 with 6 fixed points and the fixed-point-free involutions with a = 9 are removed. Two differences from k = 16 matter. Proposition 2 allows color-fixing involutions (2 divides 18 and 18/2 + 1), so φ need not be injective and G need not embed in Sym(19). And elements of order 11 and 17 pass all conditions, whereas at k = 16 condition (3) excluded 11 and 13.

**Proposition 11.1 (k = 18).** Let G be the symmetry group of a coloring with P(18).
1. Every involution of G is fixed-point-free, and every nonidentity element fixes at most 17 points. If |G| is even, every G-orbit on [36] has even size.
2. If 19 divides |G|, then G is cyclic of order 19 or the Frobenius group ℤ_19 ⋊ ℤ_3 of order 57. In the second case, an element of order 3 fixes one point of the 19-cycle and two further points, and has five 3-cycles outside the 19-cycle.

*Proof.* (1) After Corollary 10.4 the involution types in the table have no fixed point. A nonidentity element has a power of prime order, which fixes every point the element fixes, and the table allows at most 17 fixed points. An involution preserves each G-orbit and has no fixed point in it, so the orbit has even size.

(2) Let g ∈ G have order 19 and P = ⟨g⟩. Then g is a 19-cycle on a set O and fixes the 17 points of F = [36]∖O. By (1), an element fixing O pointwise is the identity.

*The normalizer.* An element h of N_G(P) maps O = supp(g) onto supp(hgh⁻¹) = O and normalizes the regular cyclic group that g induces on O. Identify O with ℤ/19 so that g acts as x ↦ x + 1; then h acts on O as x ↦ ax + b. Restriction to O is injective, so N_G(P) is a subgroup of AGL(1, 19) containing the translations: N_G(P) = P ⋊ ⟨u⟩, where u acts on O as x ↦ ax with a of order d | 18, and u has order d. In particular C_G(P) = P.
- If d is even, u^{d/2} acts on O as x ↦ −x, an involution with a fixed point, against (1).
- If 9 divides d, then v = u^{d/9} has order 9, and v³ has order 3 and fixes 0. The only type of order 3 with fixed points has 11 three-cycles and 3 fixed points; 6 of the three-cycles lie in O, so v³ has five 3-cycles in F. But the 3-cycles of v³ in F come from 9-cycles of v, three from each, and 3 does not divide 5.

So d ∈ {1, 3}. For d = 3 the type of u is the one stated.

*P is normal.* Let Ω be the G-orbit containing O.
- (a) Ω = O. Every conjugate of g is a 19-cycle with support in Ω, hence on O, so it fixes F pointwise. The normal closure M of P therefore fixes F pointwise and acts faithfully and transitively on O. By Burnside's theorem on groups of prime degree, either M has a normal Sylow 19-subgroup, or M is doubly transitive.
  - In the first case that subgroup is P. It is characteristic in M ⊴ G, so P ⊴ G.
  - In the second case |M| is divisible by 19·18, so M contains an involution fixing the 17 points of F, against (1).
- (b) Ω ≠ O. Then |Ω| = 19 + j with 1 ≤ j ≤ 17, and G acts faithfully on Ω.
  - *Primitivity.* G is primitive on Ω, by the argument in the proof of Corollary 6.3. A block system with blocks of size b, 1 < b < |Ω|, would have g either moving 19 blocks or fixing each block. In the first case |Ω| ≥ 38. In the second case the block through a point of O contains O, so b ≥ 19 and again |Ω| ≥ 38.
  - *Jordan's theorems.* As in Corollary 6.3 (Wielandt, Chapter 13), G is (j+1)-transitive on Ω, and contains the alternating group on Ω if j ≥ 3.
  - *j ≥ 3.* An element of G inducing a 3-cycle on Ω fixes at least 19 points, against (1).
  - *j = 2.* G is 3-transitive, so |G| is even, but |Ω| = 21 is odd, against (1).
  - *j = 1.* Let ω be the point of Ω∖O. Then G_ω contains P, is transitive on O by double transitivity, and acts faithfully on O.
    - If G_ω is doubly transitive on O, it contains an involution, which fixes ω, against (1).
    - Otherwise P ⊴ G_ω, so G_ω ≤ N_G(P), |G_ω| ∈ {19, 57} and |G| = 20·|G_ω| ∈ {380, 1140}.
    - By Burnside's theorem on doubly transitive groups (Dixon–Mortimer, Theorem 4.1B), a minimal normal subgroup N of G is either regular and elementary abelian, which is impossible since 20 is not a prime power, or nonabelian simple. In the latter case N is transitive, so 20 divides |N|, and |N| ∈ {20, 60, 380, 1140}.
    - Groups of order 20, 380 and 1140 are not simple. Order 20: the Sylow 5-subgroup is normal. Order 380: twenty Sylow 19-subgroups and seventy-six Sylow 5-subgroups would give 360 + 304 > 380 elements. Order 1140: n_19 = 20, and n_5 ∈ {6, 76}. For n_5 = 6, G maps into S_6, and 19 does not divide 720. For n_5 = 76 the normalizers of the Sylow 5-subgroups are cyclic of order 15, giving 608 elements of order 15, and 360 + 304 + 608 > 1140.
    - So N ≅ A_5. Since |Aut(A_5)| = 120 is prime to 19, P centralizes N, so N ≤ C_G(P) = P, which is impossible.

Hence Ω = O and P ⊴ G, so G = N_G(P). ∎

*Lean.* `Erdos835.involution_fpf_k18` in `lean/pair_count.lean` checks the first sentence of (1) for involutions: every involutory symmetry g ≠ 1 at k = 18 is fixed-point-free. Two to sixteen fixed points are excluded by Corollary 10.4 (`involution_fixed_points`). Seventeen or more are excluded by Section 14 (`fixed_points_steiner`): with one transposition and s = 16 it forces 32 fixed points, and then two transpositions with s = 14 force 28. With `fpf_involution_fixed_colors_k18`, such an involution also fixes at least 3 colors. `Erdos835.fixed_points_le_k18` (`lean/fixed_bound.lean`) checks the second sentence: a symmetry g ≠ 1 fixes at most 17 points. In general a symmetry g ≠ 1 fixes at most k points, and exactly k only if k = q or k = 2q for a prime q (`Erdos835.fixed_points_le`). The proof applies Proposition 14.1 to a power of g of prime order q: with no cycle and s = k it excludes more than k fixed points, and with one cycle and s = k − q it forces k = 2q when there are exactly k.

`scripts/k18_symmetry.py` recomputes the table and the possible multiplier orders d. The computation gives d ∈ {1, 2} at k = 16, matching Corollary 6.3, and d ∈ {1, 3} at k = 18. Without Corollary 10.4, d = 2 reappears at k = 18. The script also checks the Sylow counts.

**Corollary 11.2 (k = 18, computational).** Every element of the symmetry group of a coloring with P(18) has order 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 17, 18, 19, 34, 35 or 36. Except for order 3, the cycle type on the 36 points is determined by the order: eighteen 2-cycles, nine 4-cycles, seven 5-cycles and a fixed point, six 6-cycles, five 7-cycles and a fixed point, four 9-cycles, three 11-cycles and 3 fixed points, three 12-cycles, two 17-cycles and 2 fixed points, two 18-cycles, a 19-cycle and 17 fixed points, a 34-cycle and a 2-cycle, a 35-cycle and a fixed point, or a 36-cycle.

*Proof.* As for Corollary 6.3(2): `scripts/k18_symmetry.py` enumerates all pairs of cycle types on the 36 points and on the 19 colors, with the color cycle lengths dividing the order (the color action need not be faithful at k = 18), and keeps those whose powers of prime order all have a type of the table above after Corollaries 10.4, 12.4 and 14.2. ∎

In particular there are no elements of order 8, 10, 14, 15, 21, 22, 33, 38 or 57. Corollary 14.2 is what removes 10, 15 and 30: without it and Corollary 12.4 these orders reappear (the script checks this as a negative control). The prime-order table it uses is the one checked in Lean (`Erdos835.prime_types_k18'`); the enumeration of joint cycle types is not.

**The Frobenius case.** Suppose G ⊇ ℤ_19 ⋊ ⟨u⟩ with u of order 3. Write F as five 3-cycles of u and its two fixed points. Derive at the G-invariant 14-set D made of four of the 3-cycles and the two fixed points. Since u fixes one color, the derived large set gives an SQS(22) S_0 on ℤ/19 ∪ C, where C = {∞_0, ∞_1, ∞_2} is the fifth 3-cycle. S_0 meets every ℤ/19-orbit of 4-sets exactly once and is invariant under x ↦ 7x, ∞_0 → ∞_1 → ∞_2 → ∞_0. This is the analogue of Theorem 7.3; one level down, the corresponding LSTS(21) exists (Section 9).

As an exact cover it has 1925 items (1540 triples and 385 orbits) and 2365 options (u-orbits of 4-sets). Knuth's estimator, on three runs of 20,000 probes, gives 2.08, 2.01 and 2.19·10¹⁸ nodes for the first step (the u-orbits of the blocks through ∞_0) and 3.4·10²¹ nodes for the whole problem. For P = 17 the first step had 5·10⁶ nodes. So the split of Theorem 7.3 does not decide this case.

**Fixed-point-free involutions: a parity identity that gives nothing.** Let σ be a fixed-point-free involution of an SQS(2n), and let I be the number of σ-invariant blocks. Choose one point from each transposition, forming a set N, and count the triples meeting N in an odd number of points. There are n·C(n,2) + C(n,3) of them, and each lies in exactly one block.
- A block meeting N in j points contains 0, 3, 2, 1, 4 such triples for j = 0, …, 4. Since σ maps N onto its complement, σB meets N in 4 − j points. So the pairs {B, σB} of non-invariant blocks contribute 4 each.
- The invariant blocks are unions of two transpositions and contribute 2 each.

Hence 2I ≡ n·C(n,2) + C(n,3) (mod 4); the script checks this on SQS(10), SQS(14) and SQS(16). At k = 18, derive at a σ-invariant 14-set: n = 11, so every σ-invariant member of the derived LSQS(22) has an odd number of invariant blocks. The 55 σ-invariant 4-sets lie in the f members of σ-fixed colors, and f = 19 − 2a is odd. So the identity is consistent and excludes nothing.

**What remains at k = 18.** The following are open:
- the Frobenius group of order 57;
- elements of order 11 and 17;
- color-fixing involutions (by Section 15 every involution is fixed-point-free and fixes all colors);
- colorings whose symmetry group has order prime to 19, in particular asymmetric ones.

## 12. Involutions with one fixed point in S(m−1, m, 2m+1)

Deriving a color class at a point gives an S(k−2, k−1, 2k−1), a perfect code in the odd graph O_k (Section 1). This section shows that such a system has no involution with exactly one fixed point when k ≡ 2 (mod 4). The proof counts blocks only. It uses no parity argument and needs no search.

**Proposition 12.1.** Let m ≥ 3 be odd and h = (m−1)/2. Let S be an S(m−1, m, 2m+1) on Y = {∞} ∪ P_1 ∪ … ∪ P_m, where the P_i are disjoint pairs, and suppose every set {∞} ∪ P_{i_1} ∪ … ∪ P_{i_h} is a block. Then the number of blocks that meet every P_i in exactly one point is

$$r(m)=\frac{2^m-(-1)^h\,(m+1)\binom{m}{h}}{m+2}.$$

If m ≡ 1 (mod 4), this is negative, so no such S exists. In particular, for m ≡ 1 (mod 4) an S(m−1, m, 2m+1) has no automorphism of order 2 with exactly one fixed point.

*Proof.* For a family F of subsets of Y∖{∞}, let F(a, b, c) be the sum over B ∈ F of a^{e} b^{s} c^{d}, where B misses e of the pairs, meets s of them in one point and contains d of them. Call s + 2d = |B| the weight. Let D = a ∂/∂b + 2b ∂/∂c. Then DF is the polynomial of the multiset of all sets B∖{x}, x ∈ B: deleting the point of a pair met once turns b into a, and deleting either point of a contained pair turns c into b. With L = a + 2b + c, the family of all j-subsets of Y∖{∞} has polynomial [L^m]_j, the part of L^m of weight j. A (j−1)-set has 2m − j + 1 extensions there, so D[L^m]_j = (2m − j + 1)[L^m]_{j−1}.

Let Φ be the polynomial of the sets B∖{∞} for blocks B ∋ ∞, of weight m−1, and Ψ that of the blocks avoiding ∞, of weight m. An (m−2)-subset U of Y∖{∞} lies in exactly one block through ∞ (the block containing U ∪ {∞}), so DΦ = [L^m]_{m−2}. An (m−1)-subset U lies in exactly one block, which is U ∪ {∞} when U is counted by Φ and a block avoiding ∞ otherwise, so Φ + DΨ = [L^m]_{m−1}. By hypothesis Φ contains all C(m, h) unions of h pairs, so its coefficient at a^{h+1}c^{h} is C(m, h).

These conditions determine Φ and Ψ. Compare the coefficients of DF = G at the monomials with s singles: the coefficient of F at s+1 singles is determined by G and by the coefficient of F at s−1 singles. So a polynomial of odd weight is determined by G. A polynomial of even weight is determined by G and its coefficient at s = 0.

Let q = b² − ac. Then Da = 0 and Dq = 2ab − 2ab = 0, so D(aq^h) = 0 and D(bq^h) = aq^h. Put t = (−1)^h (m+1) C(m,h)/(m+2) and

$$\Phi=\frac{[L^m]_{m-1}}{m+2}+t\,a\,q^h,\qquad \Psi=\frac{[L^m]_{m}}{m+2}-t\,b\,q^h .$$

Then DΦ = [L^m]_{m−2}, because D[L^m]_{m−1} = (m+2)[L^m]_{m−2}. Also Φ + DΨ = [L^m]_{m−1}, because D[L^m]_m = (m+1)[L^m]_{m−1}. The coefficient of [L^m]_{m−1} at a^{h+1}c^h is m!/((h+1)!h!) = C(m,h), and that of aq^h is (−1)^h. So the coefficient of Φ there is C(m,h)/(m+2) + t(−1)^h = C(m,h). By uniqueness these are the true polynomials. The blocks meeting every pair once are counted by the coefficient of b^m in Ψ, which is 2^m/(m+2) − t = r(m).

If h is even, then r(m) < 0, because (m+1)C(m,h) > 2^m: the central coefficient C(m,h) is the largest of the m+1 coefficients C(m,i), which sum to 2^m, and they are not all equal.

For an automorphism σ of order 2 with fixed point ∞ and transpositions P_i, the hypothesis holds. A union U of h pairs is σ-invariant of size m−1, so the unique block containing U is σ-invariant, and it is U plus a σ-fixed point, which can only be ∞. ∎

For m ≡ 3 (mod 4) the count r(m) is positive and nothing follows. For m = 3, the Fano plane with the pairs cut out by the lines through a point has r(3) = 4 transversal lines. For m = 5, the unique S(4,5,11) has automorphism group M_11, whose involutions fix 3 points, which agrees with the proposition. For even m the statement is empty: an invariant (m−1)-set then contains ∞ and lies in no invariant block.

*Second proof, by double counting.* For X ⊆ Y∖{∞} let s(X) be the number of points of X whose partner is not in X. Deleting a point of X lowers s by 1 if its partner is outside X and raises s by 1 otherwise. So for any weight w on ℕ,
$$\sum_{z\in X} w\bigl(s(X\setminus z)\bigr)=s\,w(s-1)+(|X|-s)\,w(s+1),\qquad s=s(X).$$
Define w₁ on even s ≤ m−1 and w₂ on odd s ≤ m−2 from the top down by
$$s\,w_1(s-1)+(m-s)\,w_1(s+1)=[s=m]\quad(s\text{ odd}),\qquad s\,w_2(s-1)+(m-1-s)\,w_2(s+1)=w_1(s)\quad(s\text{ even},\ s\ge 2),$$
and put c₀ = w₁(0) − (m−1)w₂(1). Let A and B be the sums of w₁(s(U)) over all (m−1)-subsets U of Y∖{∞} and of w₂(s(V)) over all (m−2)-subsets V, and let D be the sum of w₁(s(U)) over the U with U ∪ {∞} a block. Each (m−1)-set U lies in exactly one block: U ∪ {∞}, or a block avoiding ∞. Each (m−2)-set V lies in exactly one block through ∞. An (m−1)-set lies in m+1 of the m-subsets of Y∖{∞}, and an (m−2)-set in m+2 of its (m−1)-subsets. Summing the displayed identity over the blocks avoiding ∞, over the blocks through ∞, over all m-subsets and over all (m−1)-subsets of Y∖{∞} gives
$$r=A-D,\qquad B=D-c_0N_0,\qquad 2^m=(m+1)A,\qquad (m+2)B=A-c_0N_0,$$
where r is the number of blocks meeting every pair once and N₀ = C(m, h) is the number of unions of h pairs. All of these are blocks through ∞, by hypothesis. Eliminating A, B and D gives (m+2) r = 2^m − c₀ (m+1) C(m, h). The weights depend only on m. `scripts/pair_weights.py` computes them exactly and finds c₀ = (−1)^h for every odd m ≤ 101. (In general this follows by applying the same linear elimination to the formal solution Φ, Ψ of the first proof.) This recovers r(m). The proof uses only double counting, so it is easy to formalize for a given m.


**Corollary 12.2.** Let k ≡ 2 (mod 4). A color-permuting involutory symmetry σ of a coloring with P(k) does not have exactly two fixed points. Consequently, for k ≡ 2 (mod 4) no coloring has a dihedral group D_{k+1} of symmetries. For the candidates k = 22, 30, 46, every involutory symmetry is fixed-point-free.

*Proof.* Since k+1 is odd, the color permutation of σ fixes a color i, so C_i is a σ-invariant S(k−1, k, 2k). Let x be one of the two fixed points. Deriving C_i at x gives an S(k−2, k−1, 2k−1) on [2k]∖{x}, invariant under σ, with exactly one fixed point. Here m = k−1 ≡ 1 (mod 4), which contradicts Proposition 12.1.

For D_{k+1}: by the first part of Corollary 10.2, an involution inverting the element of order k+1 fixes one point of the (k+1)-cycle and exactly one point outside it, so it has two fixed points.

For k ≤ 60, Theorem 6.1 admits only involutions with 0 or 2 fixed points (`scripts/dihedral_parity.py`). ∎

*Lean.* `lean/pair_count.lean` formalizes the second proof. `Erdos835.two_fixed_count` is the double count for an S(m, m+1, 2m+2) invariant under an involution with exactly two fixed points x, y, given any weights w₁, w₂ satisfying the identities above. Here the blocks through x play the role of the derived system. `Erdos835.no_involution_two_fixed` turns it into Corollary 12.2 for a coloring with P(k), k even, given weights for m = k − 1 with c₀ = 1. It also proves the counts 2^m and C(m, h) and the inequality 2^m < (m+1)C(m, ⌊m/2⌋). With the weights of `scripts/pair_weights.py`, `Erdos835.no_involution_two_fixed_k18`, `_k22`, `_k30` and `_k46` show that no involutory symmetry has exactly two fixed points for k = 18, 22, 30, 46. Changing one weight makes the Lean check fail. The step from "0 or 2 fixed points" to "fixed-point-free" is formalized too. For every even k ≥ 6, an involutory symmetry fixes at most 2 points (`Erdos835.involution_fixed_le_two`, `lean/types.lean`): it fixes at most k points (Section 14, `fixed_points_le_prime`); if it fixes at least 3, Proposition 14.1 with (k−2)/2 transpositions and s = 2 forces exactly 4 fixed points; and then invariant (k+1)-sets made of k/2 transpositions and one fixed point, and of (k−2)/2 transpositions and three fixed points, would give 1 and 3 fixed colors by Theorem 6.1(1). `Erdos835.involution_fpf_k22`, `_k30` and `_k46` combine this with Corollary 12.2, and `Erdos835.no_involution_normalizing_k22`, `_k30` and `_k46` exclude D_23, D_31 and D_47 (through `Erdos835.no_fpf_involution_normalizing`: a fixed-point-free involution normalizing a subgroup of prime order k+1 would preserve its (k+1)-cycle and fix a point of it).

Together with Corollaries 10.2 and 10.4, a dihedral group D_{k+1} of symmetries is possible only for k ≡ 0 (mod 8). Among the candidates up to 200 these are k = 16, 40, 72, 88, 96, 112, 136, 192. For k = 18 the corollary is a second proof of Corollary 10.4. It does not need k+1 to be prime. For k = 16 nothing follows, since m = 15 ≡ 3 (mod 4).

**Proposition 12.3.** Let k be even, let S be an S(k−1, k, 2k), and let M be any perfect matching of its 2k points. Let T be the number of blocks that meet every pair of M in one point, and I the number of blocks that are unions of pairs of M. Then

$$T-(-1)^{k/2}\,I=\frac{2^k-(-1)^{k/2}\binom{k}{k/2}}{k+1}.$$

*Proof.* Use the polynomials of Proposition 12.1 with the k pairs of M and no extra point. The polynomial Φ of S has weight k and satisfies DΦ = [L^k]_{k−1}. As in Proposition 12.1, it is determined by this equation and its coefficient I at s = 0. Since D[L^k]_k = (k+1)[L^k]_{k−1} and Dq = 0, we get Φ = [L^k]_k/(k+1) + u·q^{k/2} for some u. The coefficient at s = 0 gives I = C(k, k/2)/(k+1) + (−1)^{k/2}u. The coefficient of b^k gives T = 2^k/(k+1) + u. Eliminating u gives the identity. ∎

For S(3,4,8) the identity reads T − I = 2, and for S(5,6,12) it reads T + I = 12, for every perfect matching. The script checks both on all perfect matchings.

**Corollary 12.4.** Let k ≡ 2 (mod 4), and let σ be a fixed-point-free involutory symmetry of a coloring with P(k). Then σ fixes at least (k+1)·C(k, k/2)/(2^k + C(k, k/2)) colors.

*Proof.* Apply Proposition 12.3 to each color class, with M the transpositions of σ. A union of pairs of M is a σ-invariant k-set, so its color is fixed by the color permutation. Hence I = 0 for every class whose color is moved, and the C(k, k/2) unions of pairs are shared among the f fixed colors. Since k/2 is odd, a fixed color class has T = (2^k + C(k,k/2))/(k+1) − I ≥ 0. So each fixed color holds at most (2^k + C(k,k/2))/(k+1) unions of pairs, and f·(2^k + C(k,k/2))/(k+1) ≥ C(k, k/2). ∎

The bound is 2.97 for k = 18, so f ≥ 3. This removes the type with 9 color transpositions and one fixed color from the table of Section 11 (a ≤ 8 there). It removes f ∈ {1, 3} for k = 22, 30, 42, 46, and f ∈ {1, 3, 5} for k = 58. The bound grows like √(2k/π). For k ≡ 0 (mod 4) the identity gives T = (2^k − C(k,k/2))/(k+1) + I, and no restriction follows. The exact linear program of the next paragraph, with all color classes coupled, gives exactly this bound for fixed-point-free involutions at k = 16 and 18 (feasible for every f at k = 16; at k = 18, infeasible only for f = 1). For odd prime orders at k = 16 and 18, the coupled program is feasible for every surviving type.

*Lean.* `lean/pair_count.lean` proves Proposition 12.3 in the double-counting form of the second proof of Proposition 12.1: `Erdos835.matching_identity` says that for any S(k−1, k, 2k), any fixed-point-free involution σ of its points and any function F of s in the image of the local operator, (k+1)·Σ_{B∈S} F(s(B)) equals the sum of F(s(B)) over all k-sets. For k ≡ 2 (mod 4) the weights w(2j+1) = (−1)^j / (k·C(k/2 − 1, j)) give F(s) = [s = k] + [s = 0], which is T + I. `Erdos835.fpf_involution_fixed_colors` is Corollary 12.4 with these weights, and `Erdos835.fpf_involution_fixed_colors_k18` its case k = 18: a fixed-point-free involutory symmetry fixes at least 3 colors.

**Corollary 12.5.** Let k ≥ 6 with k ≡ 2 (mod 4). Every involutory symmetry of a coloring with P(k) is fixed-point-free. If k+1 is prime, no involutory symmetry normalizes a subgroup of order k+1, so the symmetry group contains no D_{k+1}.

*Proof.* By Corollary 14.3 and Theorem 6.1(1), an involutory symmetry σ fixes 0 or 2 points (Section 12, *Lean* paragraph after Corollary 12.2). Suppose it fixes exactly x and y. A σ-invariant (k+1)-set consists of transpositions and exactly one fixed point, so by Theorem 6.1(1) exactly one color i₀ is fixed. Let τ = σ∘(x y). This is a fixed-point-free involution, though not a symmetry. Every union of k/2 pairs of τ is σ-invariant, so its color is fixed, hence i₀. So the class of i₀ contains all C(k, k/2) unions of pairs of τ. Proposition 12.3, applied to this class and the matching of τ, gives T + I = (2^k + C(k, k/2))/(k+1) with I = C(k, k/2). Hence k·C(k, k/2) ≤ 2^k. But 2^k ≤ 2 + (k−1)·C(k, k/2) < k·C(k, k/2), because the middle binomial coefficient is the largest and is at least 3. The second statement follows as in Corollary 10.5. ∎

This is a second proof of Corollary 12.2 for colorings. It uses Proposition 12.3, whose weights have the closed form above, instead of Proposition 12.1, whose weights are computed separately for each m. So it is formalized for every k ≡ 2 (mod 4) at once: `Erdos835.no_involution_two_fixed_gen`, `Erdos835.involution_fpf_mod4` and `Erdos835.no_involution_normalizing_mod4` (`lean/types.lean`). `Erdos835.mweight_spec` proves the weight identity in general, and `Erdos835.class_unions_le` is Proposition 12.3 for one color class and any fixed-point-free involution of the points. Combined with Corollary 10.5: `Erdos835.involution_fpf_all` says that for every even k ≥ 6 with k ≢ 0 (mod 8), every involutory symmetry is fixed-point-free. `Erdos835.no_dihedral` says that, if moreover k+1 is prime, the symmetry group contains no D_{k+1}. `Erdos835.fpf_involution_fixed_colors_mod4` is Corollary 12.4 for every k ≡ 2 (mod 4). Proposition 12.1 itself, a statement about Steiner systems rather than colorings, remains checked in Lean only for m = 17, 21, 29, 45.

*How it was found, and what does not extend.* We listed the possible block counts of an invariant S(t−1, t, v) by orbit type (for an involution: the numbers of fixed points, contained pairs and pairs met once, with a fixed choice of one point per pair) and solved the resulting linear program in exact rational arithmetic. A first run in floating point reported spurious infeasibilities; every claim here was rechecked exactly. For involutions of S(k−1, k, 2k), the program is infeasible with exactly 2 fixed points for k ≡ 2 (mod 4), 10 ≤ k ≤ 22. The obstruction first appears at the level S(k−2, k−1, 2k−1), and Proposition 12.1 explains it. For elements of odd prime order q, with types given by the multiset of intersection sizes with the q-cycles, the exact linear program is feasible for every type left at k = 16 and k = 18. For three types the system has a unique solution, and it is a nonnegative integer vector: q = 3 at k = 16, and q = 3 (11 three-cycles) and q = 17 at k = 18. For q = 3, 11 and 17 at k = 18 the program is also feasible after deriving at one or two fixed points. So this counting gives nothing for odd orders, in particular nothing for the elements of order 3, 11 and 17 at k = 18.

`scripts/odd_graph_involution.py` checks the polynomials of the proof symbolically for odd m ≤ 41 against the coefficient recursion, and the sign of r(m) for odd m ≤ 401. It also checks the counts on the Fano plane. On S(4, 5, 11), built from the ternary Golay code, it confirms by exhaustion that no point and pairing satisfy the hypothesis. As a negative control, the formula with the wrong sign is contradicted. We did not find Proposition 12.1 in the literature, but the search was brief (perfect codes in odd graphs, automorphisms of S(t, t+1, v)); no novelty is claimed.

## 13. Symmetries of order k+1 and starters

This section looks at the top levels of a color class, the blocks that contain all but one or two of the fixed points, when the coloring has a symmetry of order p = k+1. It gives necessary conditions that are easy to state and check. They rule out nothing new: they hold at k = 16 and, with the Frobenius group, at k = 18, as far as we could check. We record them, with the checks, because they are a different route from the large sets of Section 7.

A *starter* of ℤ_p is a perfect matching of ℤ_p ∖ {0} that contains exactly one pair with difference ±d for each d = 1, …, (p−1)/2. Its p translates partition the pairs of ℤ_p.

**Proposition 13.1.** Let k be even with p = k+1 prime, and let g be a symmetry of order p of a coloring with P(k). Write O for the p-cycle of g and F for its k−1 = p−2 fixed points (this is the only type, by Theorem 6.1; see the tables of Sections 6 and 11). Label O as ℤ_p with g(x) = x+1, and the colors so that g maps color j to color j+1; let F ∪ {0} be the block of color 0 that contains F. Then:
1. for each y ∈ F, the blocks of color 0 that contain F ∖ {y}, other than F ∪ {0}, are the sets (F ∖ {y}) ∪ P with P in a starter M_y of ℤ_p;
2. the p−2 starters M_y are pairwise disjoint, so they partition the pairs of ℤ_p ∖ {0};
3. for y ≠ z in F, the blocks of color 0 that contain F ∖ {y, z} and avoid y and z are (F ∖ {y, z}) ∪ t with t in a set T_{yz} of triples of ℤ_p. It contains one triple of each ℤ_p-orbit and covers exactly the pairs of ℤ_p outside M_y ∪ M_z. Together with {y, z, 0} and the triples {y} ∪ P (P ∈ M_z), {z} ∪ P (P ∈ M_y), this is a cyclic large set of STS(p+2);
4. for each y, the sets T_{yz} (z ≠ y) partition the triples of ℤ_p that contain no pair of M_y.

*Proof.* (1) The block containing the (p−2)-set F is unique, and the constant point is called 0. Deriving color 0 at the (p−3)-set F ∖ {y} gives a perfect matching of O ∪ {y}, which pairs y with 0 (the block F ∪ {0}) and the other points of O by a matching M_y of ℤ_p ∖ {0}. Color j gives the matching M_y + j. Every set (F ∖ {y}) ∪ {a, b} with a, b ∈ O has exactly one color, so each pair of ℤ_p lies in exactly one translate M_y + j. Hence M_y uses every difference once, so it is a starter. (2) If P ∈ M_y ∩ M_z with y ≠ z, the blocks (F ∖ {y}) ∪ P and (F ∖ {z}) ∪ P of color 0 share the p−2 = k−1 points of (F ∖ {y, z}) ∪ P, which is impossible in an S(k−1, k, 2k). There are p−2 starters with (p−1)/2 pairs each, as many as the pairs of ℤ_p ∖ {0}. (3) Deriving at the (p−4)-set F ∖ {y, z} gives an STS(p+2) on O ∪ {y, z}. Its blocks through y come from the blocks containing F ∖ {z}, which are F ∪ {0} and (F ∖ {z}) ∪ P with P ∈ M_z. The k-sets (F ∖ {y, z}) ∪ t with t ⊂ O have exactly one color, so T_{yz} meets every orbit once. (4) Two blocks (F ∖ {y, z}) ∪ t and (F ∖ {y, w}) ∪ t share k−1 points, so the T_{yz}, z ≠ y, are disjoint. They avoid the pairs of M_y. There are p−3 of them with (p−1)(p−2)/6 triples each, and this equals the number of triples containing no pair of M_y, which is C(p, 3) − (p−1)(p−2)/2. ∎

*Checks* (`scripts/starter_factorization.py`, about a minute). ℤ_p has 1, 3, 25, 133, 3857 and 25905 starters for p = 5, 7, 11, 13, 17, 19; up to p = 17 this is also checked by listing all perfect matchings.
- p = 5, 7, 11: no partition as in item 2. So for k = 10 a coloring has no symmetry of order 11; this was known, since P(10) fails.
- p = 13: exactly 4 partitions, and in each of them 31 of the 55 pairs of starters admit no T_{yz} as in item 3. This agrees with the failure of P(12).
- p = 17: partitions exist; the script prints one in which all 105 pairs admit a T_{yz}. In 100 random pairs of disjoint starters, every pair admitted one. For the D_17 case (M_{σy} = −M_y, with one invariant starter) there are 92,608 partitions, so Theorem 7.3 is not implied by items 1–2.
- p = 19, Frobenius case of Section 11 (M_{uy} = 7M_y, two invariant starters): partitions exist.

Item 4 couples all T_{yz} for a fixed y: one exact cover with about 2800 items for p = 17. Neither our exact-cover solver nor CaDiCaL decided it within 20 minutes for the printed partition, and for a Frobenius-invariant partition at p = 19, with T_{uy,uz} = 7T_{yz} imposed and y a fixed point of u, CaDiCaL ran about 28 minutes without an answer. So these levels do not settle the cases G = ℤ_17 at k = 16 or G ⊇ ℤ_19 ⋊ ℤ_3 at k = 18. A full model of items 1–4, with the starters as variables, was not decided within 10 minutes even for p = 13. Starters and their use in Room squares and cyclic Steiner systems are classical; we do not claim that Proposition 13.1 is new.

## 14. Fixed points of a symmetry carry a smaller coloring

**Proposition 14.1.** Let g be a symmetry of prime order q of a coloring with P(k), with m q-cycles and a set Fix of e fixed points, and let its color permutation γ have a q-cycles and f fixed colors (Theorem 6.1). Suppose that s = k − iq satisfies 1 ≤ s ≤ e − 1 for some 0 ≤ i ≤ m. Then i = a, e = 2s, f = s + 1, and for any i cycles of g, with union I, the map S ↦ c(I ∪ S) on the s-subsets of Fix is a coloring with P(s) that uses the f fixed colors.

*Proof.* For an s-subset S of Fix, the k-set I ∪ S is g-invariant, so its color is fixed by γ. Let U be an (s−1)-subset of Fix, and let W = I ∪ U, a g-invariant (k−1)-set. Its k+1 extensions W ∪ {x} have pairwise different colors, and every color occurs. If x lies in a q-cycle, the extension W ∪ {gx} = g(W ∪ {x}) is different and has color γ(c(W ∪ {x})), so c(W ∪ {x}) is not fixed by γ. Hence the f fixed colors occur exactly at the extensions W ∪ {x} with x ∈ Fix ∖ U, so f = e − s + 1, and these extensions carry pairwise different colors. Since s + 1 ≤ e, the set I ∪ S′ with S′ ⊂ Fix of size s + 1 is a g-invariant (k+1)-set made of i cycles and fixed points; by Theorem 6.1(1), i = a. Then f = k + 1 − aq = s + 1, so e = 2s. Thus the s-subsets of the 2s-set Fix are colored with s + 1 colors, and the s + 1 extensions of each (s−1)-subset get different colors: this is P(s). ∎

*Lean.* `lean/symmetry.lean` checks a version of the proposition: `Erdos835.fixed_points_steiner` proves e = 2s, that exactly s + 1 colors are fixed, and that each fixed color gives an S(s−1, s, 2s) on the fixed points. It assumes only that I is a g-invariant set of non-fixed points with |I| = k − s, with no hypothesis on the order of g, but it does not state P(s) itself. `Erdos835.symmetry_order_five` is Corollary 14.2 for any symmetry with g⁵ = 1, without external hypotheses: the three 5-cycles come from Mathlib's cycle factorization, and S(2, 3, 6) is excluded by deriving to S(1, 2, 5) and parity.

This is the coloring analogue of the classical fact that the fixed points of an automorphism of a Steiner system S(t, t+1, v) form a subsystem. Since P(s) fails for odd s ≥ 3, for composite s + 1 (Ma–Tang), for 3 ≤ s ≤ 9 and for s = 10, 12 (the main theorem, which rests on the nonexistence of S(4,5,15) and S(4,5,17)), only s ∈ {1, 2} and the open candidates s ≥ 16 remain.

**Corollary 14.2 (k = 18).** A coloring with P(18) has no symmetry of order 5 with 6 fixed points. Hence every element of order 5 of its symmetry group has seven 5-cycles and one fixed point.

*Proof.* For the type with 6 five-cycles and 6 fixed points (3 five-cycles and 4 fixed colors), i = 3 gives s = 3 = e/2, and P(3) fails. Concretely, the four fixed color classes would induce a large set of STS(6) on the fixed points, and no STS(6) exists. ∎

**Corollary 14.3.** Let g ≠ 1 be a symmetry of prime order q of a coloring with P(k), with e fixed points, and let s₀ ∈ {1, …, q} be the least positive residue of k modulo q. Then e ≤ s₀, or e = 2s₀ and g fixes exactly s₀ + 1 colors (and the fixed points carry a coloring with P(s₀)).

*Proof.* By Section 14 (`fixed_points_le`) e ≤ k. Suppose e ≥ s₀ + 1. With i = (k − s₀)/q we have iq = k − s₀ ≤ 2k − e, so g has at least i cycles, and Proposition 14.1 with s = s₀ gives e = 2s₀ and f = s₀ + 1. ∎

So a symmetry of prime order q fixes at most 2q points, whatever k is. `Erdos835.fixed_points_residue` (`lean/types.lean`) checks the corollary except the clause on P(s₀), which `Erdos835.fixed_points_steiner` gives in the weaker form of a Steiner system per fixed color. For q = 2 and even k it gives e ≤ 2 or e = 4, and e = 4 is then excluded by Theorem 6.1(1) (`Erdos835.involution_fixed_le_two`, Section 12).

At k = 16 the proposition removes nothing. The only type with a qualifying s is q = 7, four 7-cycles and 4 fixed points, with s = 2 and a 1-factorization of K_4 on the fixed points. For the candidates up to 200, `scripts/fixed_points.py` lists the types that pass (C1)–(C3) of Theorem 6.1 and fail Proposition 14.1: at k = 40, 46, 58, 72, 78, 82, 88, 96, … one or more types of order 5, 7, 11, 13, 17, 23, 29, 31 or 47 go. Those with s = 10 use the conditional exclusion of P(10). The script also checks the key step on all 1344 automorphisms of S(3,4,8), with a non-automorphism as negative control.

*How it was found.* We tested each surviving type at k = 16 and k = 18 for linear obstructions modulo prime powers, as in `scripts/local_lattice.py`. For each invariant set D of size k − r made of cycles and fixed points, we wrote the derived large set LS(r−1, r, k+r), with its induced symmetry, as a 0/1 linear system. The system has one unknown per orbit of blocks and fixed color, and one per block and color cycle. Unit propagation and the rule that a coefficient 2 against a right-hand side 1 forces 0 come first; then the right-hand side is tested for membership in the row space over ℤ/p^a. On the type above, at r = 3, a three-term certificate modulo 2 appeared, and it is the parity of the STS(6) on the fixed points. As controls, the same test rejects an STS(13) and an STS(15) with an involution fixing one point and accepts STS(9) and STS(19), in agreement with Proposition 10.3. `scripts/symmetry_lattice.py` (with `scripts/span_mod.c`) repeats these controls and the test at the triple level, for every type of Sections 6 and 11 with an invariant set of size k − 3: all are in the span modulo 2, 4, 8, 3, 9, 5 and 7, except the type of Corollary 14.2. At the quadruple level (invariant sets of size k − 4, `python3 symmetry_lattice.py full`), the systems for k = 18, q = 11 and for k = 16, q = 5 and q = 3 are in the span modulo 2, 4, 3 and 9 (also 5, 25, 11, 17, 19, 27 where tested). For k = 16, q = 2 (all involution types, with each invariant set of size 12) they are in the span modulo 2, 4 and 8. So apart from Corollary 14.2 these linear tests exclude nothing.

## 15. Complements and fixed-point-free involutions

**Lemma 15.1.** Let k be even and let 𝓑 be a family of k-subsets of a 2k-set X such that, for every R ⊂ X with |R| < k, the number N(R) of members containing R depends only on |R|. Then the complement of a member is a member. In particular every S(k−1, k, 2k) with k even is closed under complement, and in a coloring with P(k) a k-set and its complement have the same color.

*Proof.* Let A be a k-set. For a member B, the sum of (−1)^{|R|} over the subsets R ⊆ A ∩ B is 1 if A ∩ B = ∅ and 0 otherwise, and a member disjoint from A is A^c. Summing over the members and exchanging the sums gives
$$[A^c\in\mathcal B]=\sum_{R\subseteq A}(-1)^{|R|}N(R)=K+[A\in\mathcal B],\qquad K=\sum_{j<k}(-1)^j\binom kj N_j,$$
where N_j is the common value of N(R) for |R| = j, and N(A) = [A ∈ 𝓑]. K depends only on k. Applying this to A^c gives [A ∈ 𝓑] = K + [A^c ∈ 𝓑], so K = 0. A Steiner system S(k−1, k, 2k) has N_j = C(2k−j, k−1−j)/(k−j), and each color class of a coloring with P(k) is one. ∎

This is the complement symmetry of Section 1, which was already known (Section 4). The proof here avoids balanced functions and is the one checked in Lean.

**Theorem 15.2.** Let k ≥ 4 be even, and let (σ, γ) be a symmetry of a coloring with P(k) such that σ is a fixed-point-free involution of the points. Then γ fixes every color.

*Proof.* Let B be a transversal of the k transpositions of σ, that is, a k-set meeting each of them in one point. Then σB = B^c, so γ(c(B)) = c(σB) = c(B^c) = c(B) by Lemma 15.1. A union U of k/2 transpositions is σ-invariant, so γ(c(U)) = c(U) as well. Hence a color i with γ(i) ≠ i has no transversal and no union of transpositions in its class: T = I = 0 in Proposition 12.3, which then reads 0 = (2^k − (−1)^{k/2} C(k, k/2))/(k+1). This is false, because C(k, k/2) < 2^k. ∎

**Corollary 15.3.** Let k ≥ 4 with k ≡ 0 (mod 4). A coloring with P(k) has no fixed-point-free involutory symmetry.

*Proof.* By Theorem 15.2 such a symmetry fixes every color, and by Proposition 2 (q = 2) this needs 2 ∣ k/2 + 1. ∎

**Corollary 15.4.** Let k ≥ 6 be even, and let G be the symmetry group of a coloring with P(k).
1. If k ≡ 2 (mod 4), every involution of G is fixed-point-free and fixes every color, so it lies in the kernel of the action φ on colors.
2. If k ≡ 4 (mod 8), G has odd order.
3. If k ≡ 0 (mod 8), every involution of G fixes exactly two points, G has no element of order 4, and its Sylow 2-subgroups have order at most 2.

*Proof.* (1) Corollary 12.5 and Theorem 15.2. (2) By Corollary 10.5 every involution is fixed-point-free, and Corollary 15.3 excludes it. (3) An involution fixes at most 2 points (Section 12, `involution_fixed_le_two`), an even number since 2k is even, and not 0 by Corollary 15.3. If g has order 4, then h = g² fixes exactly two points, and g preserves the set M of the other 2k − 2 points. On M, g has no fixed point and no 2-cycle, since either would be fixed by h. So all cycles of g on M have length 4, and 4 divides 2k − 2, which is false for even k. A 2-subgroup is then elementary abelian. A Klein four-group {1, σ, τ, στ} would have (2k + 2 + 2 + 2)/4 = (k + 3)/2 orbits on the points by Burnside's lemma, which is not an integer. ∎

Among the open candidates below 200, (2) applies to k = 28, 36, 52, 60, 100, 108, 148, 156, 172, 180, 196, and (3) to k = 16, 40, 72, 88, 96, 112, 136, 192.

**k = 16.** The involutions with 16 transpositions disappear from the table of Corollary 6.2: every involution has 15 transpositions and 2 fixed points (and 8 color transpositions and one fixed color). With this, `scripts/k18_symmetry.py` (item 6) finds that the element orders are 1, 2, 3, 5, 7, 14, 15 and 17; the orders 4, 6, 8, 10 and 16 of Corollary 6.3(2) go (they come back if the fixed-point-free involutions are kept, the negative control). With Corollary 6.3(3) and 15.4(3): if 17 does not divide |G|, then |G| divides 2·3·5·7 = 210. The cases ℤ_17 and D_17 of Corollary 6.3(4) are unchanged.

**k = 18.** Every involution is fixed-point-free and fixes all 19 colors, so the rows with a ≥ 1 color transpositions leave the table of Section 11. The kernel K of φ contains every involution. By Proposition 2 its elements of prime order have order 2 (for q = 3, 3 ∤ 18/3 + 1), so K is a 2-group. By Corollary 11.2 every element of order 2 or 4 is fixed-point-free (eighteen 2-cycles or nine 4-cycles), so every 2-subgroup of G acts semiregularly on the 36 points and has order dividing 36. Hence |K| ≤ 4 and the Sylow 2-subgroups of G have order at most 4. (This last step uses Corollary 11.2, which is computational.) The element orders of Corollary 11.2 do not change.

*Lean.* `lean/complement.lean`:
- `Erdos835.compl_mem_iff` is Lemma 15.1 for families, and `Erdos835.col_compl` its form for colorings.
- `Erdos835.mweight_spec_even` gives the weights of Proposition 12.3 for every even k ≥ 4.
- `Erdos835.fpf_involution_fixes_colors` is Theorem 15.2 and `Erdos835.no_fpf_involution_mod4` Corollary 15.3.
- `Erdos835.symmetry_odd_order_mod8` is Corollary 15.4(2), in the form "g^{2m} = 1 implies g^m = 1".
- `Erdos835.involution_two_fixed_mod8` is the first clause of 15.4(3). The clauses on elements of order 4 and on Klein four-groups are proved on paper only.
- `Erdos835.prime_types_k16'` and `Erdos835.prime_types_k18''` are the refined tables at k = 16 and 18.

*How it was found.* We added the complement symmetry to the counting of Proposition 12.3. Complement closure alone adds nothing to the type counts: for every perfect matching the number of blocks of each self-complementary type must be even, and this holds for every value of I at every candidate k ≤ 112, and integer programs for complement-closed type counts with other partitions are feasible even at k = 10 (item in Section 9). The point is the interaction with σ: a transversal is mapped by σ to its complement.
