# Coupled quadruple links and safe pins for Erdős #835

**Scope.** These conditions follow from a hypothetical original solution at
(k=16) with an order-17 point symmetry. They do not follow from the
existence of an isolated cyclic SQS(20) and do not exhibit one.

Use the 17-point moving set (O=mathbb Z_{17}) and the set (F) of 15 fixed
points. Normalize one base colour so its block through (F) is
(Fcup{0}). For each (iin F) let (M_i) be the starter of pairs in
blocks with fixed part (Fsetminus{i}). These starters partition the
edges on (Osetminus{0}). Let (T_{ij}) be the finite triple systems
from Proposition 13.1 of [the research notes](https://github.com/userfypp/loose-ends/blob/1202451693c310c3236b1b22b3e73e2a32ed0048/problems/erdos_0835/research_notes.md#13-symmetries-of-order-k1-and-starters).
For (tininom{O}{3}), put
[
  E_t={{i,j}:tin T_{ij}}.
]
It is a perfect matching of the fixed indices (i) for which (t)
contains no edge of (M_i): the (T_{ij}) for fixed (i) partition
exactly those triples. Its size is 7 when (0in t), and 6 otherwise.
The reason is that (t) then has respectively one or three nonzero
edges, and any two such edges belong to different starters because they
share a point.

Fix a finite quadruple (B). For each fixed triple (J), the derived
SQS(20) link on (Ocup J) includes (B) exactly when the original
base has block (Bcup(Fsetminus J)). Denote the collection of such
triples (J) by (mathcal A_B). Then (mathcal A_B) is a triangle
decomposition of
[
   K_{15}setminus igcup_{tininom B3} E_t.
]
To prove this fix (P={i,j}subset F). The 15-set ((Osetminus
B)cup P) extends to a unique base block. An extension by (xin B)
has as its complement the block with finite triple (Bsetminus
{x}) and fixed part (Fsetminus P). An extension by (uin Fsetminus
P) has as its complement the block with finite quadruple (B) and
fixed part (Fsetminus(Pcup{u})). Base colours are complement-closed,
so exactly one of these alternatives occurs. Thus each retained edge
(P) occurs in exactly one triangle, and the four removed matchings
are disjoint. Moreover, for every orbit of finite quadruples, the 17
sets (mathcal A_{B+a}), (ain O), partition all 455 fixed triples:
each (Ocup J) uses exactly one representative of that orbit.

If (0in B), the removed matchings have total size (3cdot7+6=27),
so (|mathcal A_B|=(105-27)/3=26). Otherwise they have total size 24,
and (|mathcal A_B|=27). In fact, for each fixed point (i),
[
 igl|{Jinmathcal A_B:iin J}igr|=5+igl|M_icap 	binom B2igr|.
]
Indeed, (i) is absent from exactly two of the four removed matchings
per starter edge of (B): each internal edge lies in two faces,
and no face can contain two disjoint edges. Thus its degree in the
triangle-decomposed graph is (14-4+2|M_icapinom B2|). This degree
is twice the claimed count.

## Pinning without losing any original cyclic solution

As a consequence one may demand an arbitrary finite quadruple (B)
and an arbitrary nonzero pair (e) in the same designated link, where
the latter is imposed as the block through the two extra points
opposite its starter index. The starter containing (e) is unique,
and at least five links in (mathcal A_B) contain its index. Relabel
the retained fixed triple to the three conventional extra names.

A stronger specific reduction uses
[
  B={1,4,13,16},quad e={1,16},quad
  e_1={1,4},quad e_2={13,16},quad e_3={1,13}.
]
The three alternative edges are in distinct starters: (e_1,e_2)
have the same unsigned difference, and (e_3) meets both. Each meets
(e), so they also avoid the starter (i) containing (e). Because
(esubset B), the degree of (i) in the triangle-decomposed graph
is at least 12; at most two other fixed indices are missing. At
least one of the three alternative starters has its index (j)
adjacent to (i) there. The edge ({i,j}) is then in one triangle
of (mathcal A_B). That link contains (B) and includes both
the double-extra block for (e) and the double-extra block for the
corresponding (e_a), with different pairs of extras. Finally,
negation fixes (B,e,0) and swaps (e_1) and (e_2), so only
the two cases (e_1) and (e_3) need be checked. These are canonical
choices for testing the original problem, not an assertion that
any isolated link satisfies them.

Concretely, on (Ocup{17,18,19}), require the four blocks
({0,17,18,19}, B, ecup{18,19}, e_acup{17,19}).
If **both** complete pinned exact cover instances are UNSAT, the
original order-17 case is impossible. A SAT witness in either is
a real cyclic SQS(20) with those pins, but need not lift. A cutoff
does not rule anything out. Do not combine these pins with the
previous rank-19 pin unless the joint choice is justified separately.
