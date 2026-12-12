# Two refinements of the trade-distance obstruction

## 1. A power-sum proof for every odd prime

Let $p\ge5$ be prime and let $C_p$ act by translation on $\mathbb F_p$,
fixing all other points. For either of the following systems, a nonempty
trade that preserves the translation-orbit multiset cannot have minimum
volume:

* a Steiner quadruple system on $\mathbb F_p$ plus three fixed points;
* an $S(p-2,p-1,2p-2)$ system on $\mathbb F_p$ plus $p-2$ fixed points.

Consequently the distances between distinct translation transversals are
at least 12 blocks per side in the first case and $3\cdot 2^{p-3}$ in
the second. This uses the classical first gap in the spectrum of trade
volumes (Theorem A in [Asgari–Soltankhah, arXiv:0806.1390](https://arxiv.org/pdf/0806.1390),
attributed to Mahmoodian and Soltankhah).

For $k$ even, the minimum $(k-1,k)$ Steiner trade consists of the even
and odd transversals of $k$ disjoint pairs, as proved in
[the trade-distance note](cyclic_trade_distance.md). The classification works
also for $k\equiv2\pmod4$: for an odd transversal, a negative completion
of one of its $(k-1)$-subsets cannot take an endpoint from an already
occupied pair. A resulting double pair and a single pair could both be
flipped in a positive transversal to change its intersection parity
with that completion, contradicting minimality. Thus the negative
completion necessarily uses the missing pair and is the given odd
transversal.

Let $a$ be the number of pairs of two finite points. In both settings
$a\ge1$. For the quadruple trade, at most three of the four pairs can
have any fixed point. For the $(p-2,p-1)$ trade, all $2p-2$ points occur,
so the numbers of finite, mixed and fixed pairs are $a$, $p-2a$ and
$a-1$. If $a=1$, both settings have at least two mixed pairs and no
pairs of two fixed points. Fix all mixed choices except for omitting the
fixed endpoint of one pair, whose finite endpoint is $z$. The two
opposite blocks then have finite parts $\{x,z\}$ and $\{y,z\}$, where
$\{x,y\}$ is the unique finite pair. Their orbits can agree only if
$x+y=2z$. Choosing another mixed pair requires a different midpoint,
a contradiction.

For $a\ge2$, fix the choices in every other pair by prescribing the
subset of fixed points. Let $n<p$ be the total number of finite points
chosen in this slice, and let $\overline z=(z_1+\cdots+z_n)/n$.
If the orbit multisets are equal, the alternating sum of the
translation-invariant symmetric power sum
$$
 P_{n,a}(z)=\sum_{i=1}^{n}(z_i-\overline z)^a
$$
over the $2^a$ endpoint choices must be zero in $\mathbb F_p$.
The only monomial that contributes is the squarefree product of all
$a$ varied coordinates: others omit a varied coordinate, since
the degree is $a$. Its coefficient is
$$
 a!\left((n-a)(-1/n)^a+a(1-1/n)(-1/n)^{a-1}\right)
 =\frac{(-1)^a a!(1-a)}{n^{a-1}}.
$$
Indeed, among the $n$ power terms, the $(n-a)$ indices outside
the varied coordinates use coefficient $-1/n$ on all of them;
the remaining $a$ indices use $1-1/n$ on their own coordinate.
The displayed coefficient is nonzero since $2\le a\le n<p$.
The alternating sum is, up to its fixed sign, this coefficient times
the product of the $a$ nonzero endpoint differences. This contradiction
proves the claim without a residue table or a special choice of $n$.

## 2. A necessary form at the next volume on $2k$ points

For every $k\ge4$, a Steiner $(k-1,k)$ trade on $2k$ points with
volume $3\cdot2^{k-2}$ has the following form, up to relabelling and
exchange of signs:

* There are $k-4$ disjoint pairs and two remaining sets $Q_1,Q_2$ of four
  points each. A block selects one point of each pair and two points
  in each $Q_i$.
* The six pairs of each $Q_i$ split into three parallel classes, each
  made up of an edge and its complementary edge. Label the classes by
  $0,1,2$ in a coupled order on the two $Q_i$.
* A block is used exactly when the two parallel-class labels differ.
  The off-diagonal classes form a 6-cycle in the bipartite graph on
  the three classes of each $Q_i$, and its alternating signs give
  the signs of the core blocks. Switching any of the $k-4$ outside
  pairs reverses the sign.

In particular a distance of $49\,152$ in the original order-17 branch
would require exactly this trade, with 12 outside pairs and the
8-point core. This **does not** yet exclude the volume
$49\,152$ in the cyclic problem.

**Proof.** Put $t=k-1$. The unsigned support, represented by
binary incidence vectors, is a simple $[t]$-unitrade: every subset of up
to $t$ points is contained in an even number of support blocks, by
the trade equalities. Its volume is $2^{t+1}-2^{t-1}$.
By Lemma 11 and Proposition 17(i) of
[Ghorbani, Kamali, Khosrovshahi and Krotov, *On the volumes and
affine types of trades*](https://arxiv.org/pdf/1810.02296),
this is Type (A), and the support is the symmetric difference of
two affine $k$-spaces whose intersection has dimension $k-2$.
Thus the support is the union of six cosets of a common
$(k-2)$-dimensional direction space $H$.

Group the $2k$ coordinates by the linear forms $\alpha:H\to\mathbb F_2$
given by their restrictions to $H$. Let $y+H$ be a coset in the support.
All its vectors have weight $k$, so
$$
 0=\sum_{i=1}^{2k}(-1)^{y_i}(-1)^{\alpha_i(h)}\qquad(h\in H).
$$
Orthogonality of the characters of $H$ implies that within each
coordinate class there are equal numbers of zeros and ones in $y$.
Thus every nonempty class has even size, and every size-two class
is a complementary pair on the entire support. The distinct nonzero
forms span $H^*$, since the coordinate map of $H$ is injective.
Their number $q$ is therefore one of $k-2,k-1,k$.

The following table enumerates the possibilities. Here the zero-form
class, if present, is included in the size description, and every
unmentioned nonzero class has size two. The support has
$6\cdot2^{k-2}$ vectors.

| $q$ | exceptional classes, if any | conclusion |
|---:|---|---|
| $k$ | none | at most $2^k$ vectors |
| $k-1$ | zero class of size 2 only | at most $2^k$ vectors |
| $k-1$ | one nonzero class of size 4 | one 4-set and $k-2$ complementary pairs |
| $k-2$ | zero class of size 4 only | one 4-set and $k-2$ complementary pairs |
| $k-2$ | one nonzero class of size 4 and a zero class of size 2 | one 4-set and $k-2$ complementary pairs |
| $k-2$ | one nonzero class of size 6 | one 6-set and $k-3$ complementary pairs |
| $k-2$ | two nonzero classes of size 4 | two 4-sets and $k-4$ complementary pairs |

The first two rows cannot supply enough support vectors. In each row
with one 4-set, the support size forces all possible combinations of
the pair choices and the 2-subsets of that 4-set. Fix all pair choices
and one point of the 4-set. These $k-1$ specified points occur in
three support blocks, violating the equality of positive and negative
counts. In the 6-set row, the $q=k-2$ nonzero forms are a basis of
$H^*$. As a result changes in all $k-3$ outside pairs can be made
independently while leaving the 6-set choice unchanged. At fixed
outside choices the support gives a Steiner $(2,3)$ trade on six
points, with 12 triples in total and six in each sign. This is
impossible: six triples on one sign would cover 18 distinct pairs
out of the available 15.

In the remaining row, the same basis argument makes all outside pair
choices independent, and also makes the core support invariant under
complementing the selected edge within either $Q_i$. Two blocks that
differ at exactly one outside pair have opposite signs, by the
Steiner condition, giving the alternating product. Fixing all outside
choices leaves a Steiner $(3,4)$ trade of volume 12, selecting two
points of each $Q_i$.

For a fixed edge $e$ of $Q_1$, its row of edges of $Q_2$ consists, if
nonempty, of two distinct perfect matchings with opposite signs.
Indeed each sign gives a matching by the Steiner condition, and the
degrees at every vertex agree across signs. A nonempty row has four
entries: a matching of size one on either sign would force the same
edge on both, and larger than two is impossible. Since there are 24
core support blocks, all six rows occur. The same holds for columns.
The missing matching in each row depends only on the class of $e$,
since complementing $e$ preserves support. Every class of $Q_2$
is missing from exactly one class of $Q_1$, by the column degree.
Relabel so the missing class map is the identity. Signs are constant
on a pair of complementary edges in each nonempty row and column;
hence the six off-diagonal class assignments admit precisely one
alternation up to exchange of the two signs. This proves the
classification. Conversely, the class-cycle construction balances
every triple in the core and has no repeated triple in either side;
multiplication by each outside paired switch preserves the
Steiner trade property.
