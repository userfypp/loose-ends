# A fixed-point restriction for second-volume trades at order 17

Suppose two distinct cyclic transversal $S(15,16,32)$ systems for the same
translation action on $\mathbb F_{17}\sqcup F$ ($|F|=15$) differ in exactly
$49\,152$ blocks per side. Use the second-volume classification in
[the trade addendum](cyclic_trade_addendum.md), based on the low-weight
Reed–Muller classification in
[Ghorbani, Kamali, Khosrovshahi and Krotov](https://arxiv.org/pdf/1810.02296),
Lemma 11 and Proposition 17. It describes the trade as a product of 12
paired switches with a core on two 4-sets $Q_1,Q_2$. The core selects
one edge from each $Q_i$. Its edge matching classes are labelled
$0,1,2$, and the selected class combinations are exactly the
off-diagonal entries of the skew sign matrix
$$
 \epsilon=\begin{pmatrix}0&1&-1\\-1&0&1\\1&-1&0\end{pmatrix}.
$$

**Proposition.** The core $Q_1\sqcup Q_2$ contains **at most one**
of the 15 fixed points.

Throughout, equality of orbit multisets implies equality on any
slice obtained by prescribing the exact subset of fixed points.
In an outside pair with one fixed endpoint, the prescribed fixed
subset decides which endpoint is used. It also fixes each choice
in a pair of two fixed points. The freely varying outside pairs are
therefore precisely those with two finite endpoints. Write $a$ for
their number. Whenever a slice is an alternating product on at
least two finite pairs with any remaining finite entries held
constant, it cannot preserve orbit multisets: the centred power-sum
proof in the trade addendum applies verbatim. If exactly one finite
pair varies, and two different choices of an outside mixed pair
can be used to supply a single other finite entry, the midpoint
contradiction in that proof applies.

## A core group cannot contain two fixed points

If there is a core block made up entirely of fixed points, prescribe
those four fixed core points. The core slice then consists of just
that one block. The 24 outside points include at least 13 finite
points (the core contains at most four finite points), so $a\ge1$.
If $a=1$, there are at least 11 mixed outside pairs, supplying
the two choices of the extra finite entry for the midpoint argument.
Thus an all-fixed core block is impossible.

Suppose $Q_1$ contains two fixed points, and prescribe both endpoints
of one of its fixed edges $e$.

* If $Q_2$ has no fixed point, the corresponding signed row in $Q_2$
  is the difference of two distinct perfect matchings of $K_4$.
  This is an alternating product of two disjoint finite pairs:
  for example, $ab+cd-ac-bd=(a-d)(b-c)$ in the formal block polynomial.
  This reduces the slice to the power-sum obstruction.
* If $Q_2$ has exactly one fixed point, prescribe that point too.
  The row then has one positive and one negative finite partner,
  since exactly one of the three matching classes is omitted. This
  yields one extra varying finite pair. If $a\ge1$, use the
  power-sum obstruction. If $a=0$, there are at least 12 finite
  outside points (the core contains at least three fixed points).
  Since all 12 outside pairs then have at most one finite point,
  every outside pair is mixed. This gives the requisite two midpoint
  comparisons.
* If both groups have at least two fixed points, there is an
  all-fixed core block except when each group has exactly two fixed
  points and their fixed edges have the same class. Indeed three
  points of a 4-set supply an edge of each class. In the exception,
  prescribe the two fixed points of $Q_1$ and just one fixed point
  of $Q_2$. The row again has one positive and one negative finite
  partner: its edge from this fixed point to the other fixed point
  is the omitted class. Here at least 13 finite points are outside
  the core, so $a\ge1$ and the extra varying pair gives the
  power-sum obstruction.

This proves that each core group has at most one fixed point.

## One fixed point in each core group is also impossible

Prescribe the fixed core point of both $Q_1$ and $Q_2$. The other
chosen point of each group is one of three finite points, say
$x_0,x_1,x_2$ and $y_0,y_1,y_2$, respectively, indexed by the matching
class of the edge through the fixed point. Thus the signed core slice
consists of $(x_i,y_j)$ with matrix $\epsilon$ above. Its row and
column sums vanish. There are 11 finite points outside the core, so
there is a mixed outside pair. Prescribe the finite endpoint of
exactly one mixed outside pair and the fixed endpoints of all other
mixed outside pairs. The resulting slice has
$$
 n=a+3,\qquad 0\le a\le5
$$
finite points: one choice in each varying outside pair, one
constant finite point, and the two finite core points.

Write
$$
 H_{rs}=\sum_{i,j=0}^2\epsilon_{ij}x_i^r y_j^s.
$$
For each degree $d$ use the translation-invariant centred power sum
$P_{n,d}(z)=\sum_{\ell=1}^n(z_\ell-\bar z)^d$ over $\mathbb F_{17}$.
For a monomial on $s$ distinct coordinates with positive
exponents $r_1,\ldots,r_s$ adding to $d$, its coefficient is
$$
 \frac{d!}{r_1!\cdots r_s!}(-1/n)^d
 \left(n-s+\sum_{\ell=1}^s (1-n)^{r_\ell}\right).
$$
This follows by separating the $s$ power terms whose centred
coordinate is used by the monomial from the other $n-s$ terms.
In the signed sum, every varied outside coordinate must occur,
and both core coordinates must occur: for the core this follows
from its zero row and column sums. Each varied outside coordinate
of exponent one gives its nonzero endpoint difference. In each
of the following degrees, terms using a higher exponent on an
outside coordinate or a positive exponent on the constant
coordinate have lower total core degree, and their core moments
vanish once the preceding step is established.

* **Degree $a+2$.** Only the squarefree product contributes, with
  nonzero coefficient as in the addendum. Equal orbit multisets
  give $H_{11}=0$. For our skew matrix, $H_{11}$ is, up to sign, the
  determinant of the three vectors $\mathbf 1,x,y$. Since the
  $x_i$ are distinct, this forces $y_i=A x_i+B$ for some $A\ne0$.
* **Degree $a+3$.** The core contributions have exponents $(2,1)$
  and $(1,2)$. Their common coefficient (after the factor
  $(a+3)!(-1/n)^{a+3}/2$) is $n(n-a-2)=n$, nonzero. The signed
  sum thus forces $H_{21}+H_{12}=0$. Put
  $D=\sum\epsilon_{ij}x_i^2 x_j$, a nonzero Vandermonde
  determinant up to sign. Substituting $y_i=A x_i+B$ and using
  skew-symmetry gives $H_{21}+H_{12}=A(1-A)D$, so $A=1$.
* **Degree $a+4$.** Now $H_{22}=2BD$ and
  $H_{31}+H_{13}=-3BD$. Terms of core degree 3 have the same
  coefficient on $(2,1)$ and $(1,2)$ by symmetry of the power sum;
  thus their sum vanishes by the preceding step even if outside
  or constant factors occur. The other contributing core
  exponents are $(3,1),(1,3),(2,2)$, all with outside exponent one.
  Removing the common factor $(a+4)!(-1/n)^{a+4}$, their respective
  coefficients are $B_{31}/6,B_{31}/6,B_{22}/4$, where
  $$
     B_{31}=-n^3+3n^2-(a+3)n,\qquad
     B_{22}=2n^2-(a+3)n.
  $$
  The resulting sum is proportional to
  $$
   -3BD\, B_{31}/6 + 2BD\, B_{22}/4
   = BD\,n^2(n-1)/2.
  $$
  It is nonzero: $D\ne0$, $3\le n\le8$, and $B\ne0$ because
  $y_i=x_i+B$ with the $x$ and $y$ point sets disjoint.
  This contradicts equality of orbit multisets.

Only core fixed-point profiles $(0,0),(0,1),(1,0)$ remain for
second-volume switches. No nonexistence conclusion for those
profiles or for the original design is asserted.
