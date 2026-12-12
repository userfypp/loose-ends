# Trade distance in the order-17 branch of Erdős #835

These are separation bounds, not nonexistence results. They apply without any
assumption on binary rank. We use the convention that trade volume is the number
of blocks on **one** side, i.e. half the size of the symmetric difference.

**Theorem.** Fix the translation action on $\mathbb F_{17}$, acting trivially on
all other points.

1. Two distinct Steiner quadruple systems on $\mathbb F_{17}\sqcup I$, $|I|=3$,
   each meeting every translation orbit of 4-subsets exactly once, differ in at
   least **12 blocks per side**. In particular, they have at most 273 common
   blocks.
2. Two distinct $S(15,16,32)$ systems on $\mathbb F_{17}\sqcup F$, $|F|=15$,
   each meeting every translation orbit of 16-subsets exactly once, differ in at
   least **49,152 blocks per side**. In particular this applies to two distinct
   base colour classes of order-17-equivariant colourings in the original
   $k=16$ problem, for the **same** point action. Indeed no 16-set is fixed by a
   nontrivial translation (there are only 15 fixed points), and the action
   cycles the 17 colours, so each colour occurs once in every orbit.

## Minimum trades

Let $T^+,T^-$ be the nonempty differences between two $S(k-1,k,v)$
systems, and let $w(B)$ equal $1,-1,0$ according as $B$ is positive,
negative or neither. The sum of $w$ over blocks containing a prescribed
proper subset of size less than $k$ is zero: this holds for $(k-1)$-subsets
by definition and follows for smaller subsets by double counting supersets of
size $k-1$. Given $B\in T^+$ and $U\subseteq B$, inclusion–exclusion gives

$$
 \sum_{C:C\cap B=U} w(C)
 =\sum_{U\subseteq R\subseteq B}(-1)^{|R|-|U|}
   \sum_{C\supseteq R}w(C)=(-1)^{k-|U|}.
$$

Summing over $|U|=j$, each intersection layer with $j\equiv k\pmod 2$
requires at least $\binom{k}{j}$ positive blocks. Thus the volume is at
least $2^{k-1}$. At equality the positive blocks occupy exactly those even
parity layers relative to **every** positive $B$ (since we use even $k$);
every negative block meets every positive block in an odd number of points.

Here is the equality classification for even $k\ge4$. Every point of the
support has positive degree at least $2^{k-2}$, by applying the same bound
to the derived trade at that point, on $(k-1)$-sets. Hence the support has
at most $2k$ points. A given positive block $B$ has a disjoint positive
mate $C$ by the layer $j=0$, so the support is $B\sqcup C$. For each
$x\in B$, the negative block extending $B\setminus\{x\}$ has the form
$N_x=(B\setminus\{x\})\cup\{y_x\}$ with $y_x\in C$. These extensions
are distinct and $x\mapsto y_x$ is a bijection: a repeated $y_x$ would
leave a common $(k-1)$-subset of two negative blocks. For an arbitrary
positive $P$, the difference
$$
 |P\cap N_x|-|P\cap B|=\mathbf 1_{y_x\in P}-\mathbf 1_{x\in P}
$$
is odd. Thus $P$ chooses exactly one point from each pair $\{x,y_x\}$
and switches an even number of pairs from $B$. There are $2^{k-1}$ such
transversals, so all of them occur. To recover the negative side, let $D$
be an odd transversal and take a $(k-1)$-subset $U$ of it. Its negative
extension must use the missing pair. Otherwise it would contain both
points in one pair and one point in each of $k-2$ pairs; flipping the
choices in its double pair and in a single pair of any positive transversal
would preserve the positive side but change intersection parity, a
contradiction. Of the two extensions using the missing pair, one is
positive, so the negative extension is $D$. This proves that equality
has precisely the two alternating sets of transversals of $k$ disjoint
pairs.

## Orbit obstruction by centred elementary symmetric polynomials

A trade between translation transversals must have the same multiset of
translation orbits on its two sides. Suppose it is a minimum trade as
above, and write $a$ for the number of pairs with two finite points.
Fix the exact subset of fixed points occurring in a block. This determines
the choices in every pair except the $a$ finite pairs, provided one fixed
endpoint has been prescribed for every pair with two fixed endpoints. In
the cases below $a>0$. Let $n$ be the number of finite entries. For
$a\ge2$, use the symmetric, translation-invariant polynomial
$$
 E_{n,a}(z_1,\ldots,z_n)
 = e_a(z_1-\overline z,\ldots,z_n-\overline z),
 \qquad \overline z=\frac{z_1+\cdots+z_n}{n}
 \quad\text{in }\mathbb F_{17},
$$
where $e_a$ is elementary symmetric of degree $a$.
Equal orbit multisets imply that the alternating sum of $E_{n,a}$
over the $2^a$ choices of finite endpoints is zero. Each monomial
not using all the $a$ varied coordinates cancels. Since the degree
is $a$, the remaining sum, up to sign, is the product of the $a$
nonzero endpoint differences times the coefficient of the squarefree
monomial in the varied coordinates. Expanding the translated elementary
symmetric polynomial gives this coefficient as
$$
 c(n,a)=\sum_{j=0}^{a}(-1/n)^j\,j!\binom a j\binom{n-a+j}{j}
 \pmod{17}.
$$
Indeed the term indexed by $j$ is
$\binom{n-a+j}{j}(-\overline z)^j e_{a-j}(z)$; the squarefree
coefficient in $(\sum z_i)^j e_{a-j}(z)$ is $j!\binom a j$.
Thus an available choice of $n$ with $c(n,a)\ne0$ suffices.

For $a=1$ in either case below there are no pairs with two fixed
points and at least two mixed pairs. Let $\{x,y\}$ be the unique
finite pair. Select the fixed endpoints of all but one mixed pair.
If the omitted fixed endpoint has finite partner $z$, the two
alternating blocks have finite parts $\{x,z\}$ and $\{y,z\}$.
Equality of their translation orbits forces $x+y=2z$:
two unordered pairs of finite points are translates if and only if
their differences agree up to sign, and $x\ne y$.
Choosing a different mixed pair gives a different midpoint $z$,
a contradiction.

**Four-subsets.** There are at most three fixed points, so $a\ge1$.
For $a=1$ all three other pairs are mixed, as needed above.
For $a\ge2$, choose a fixed endpoint from each doubly fixed pair
and the finite endpoint from each mixed pair. Then $n=3$ or $4$;
the only relevant coefficients are $c(n,2)=1/n$,
$c(n,3)=4/n^2$, and $c(4,4)=15/32$.
All are nonzero modulo 17. This excludes volume 8.

**Sixteen-subsets.** The 16 pairs cover all 32 points. Since 17 are
finite and 15 fixed, the numbers of finite pairs, mixed pairs and
fixed pairs are $a,17-2a,a-1$, where $1\le a\le8$.
The case $a=1$ was covered above. For $a=2,\ldots,7$, choose
fixed endpoints in all mixed pairs, giving $n=a$. For $a=8$,
choose the finite endpoint in the unique mixed pair, giving $n=9$.
The residues are:

| $a$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 9 |
| $c(n,a)\pmod {17}$ | 9 | 8 | 1 | 11 | 2 | 16 | 13 |

This excludes volume $2^{15}$.

**From forbidden minimum trades to the bounds.** The classical
first trade-spectrum gap excludes volumes strictly between
$2^t$ and $2^t+2^{t-1}$ for a $t$-trade. See Theorem A in
[Asgari and Soltankhah, *On the non-existence of some Steiner
$t$-$(v,k)$ trades of certain volumes*](https://arxiv.org/pdf/0806.1390),
where it is attributed to Mahmoodian and Soltankhah. After excluding
the volume $2^t$ by the orbit argument above, the lower bounds are
$2^3+2^2=12$ and $2^{15}+2^{14}=49\,152$, respectively.

### Reproducing the coefficient calculation

This Python snippet checks the table by the explicit formula and by
finite differences, which evaluates $E_{n,a}$ directly with $j$ of
the varied coordinates set to 1 and all others to 0.

~~~python
from math import comb, factorial

def formula(n, a):
    u = pow(n, -1, 17)
    return sum((-u)**j * factorial(j) * comb(a,j) * comb(n-a+j,j)
               for j in range(a+1)) % 17

def evaluation(n, a, j):
    mean = j * pow(n, -1, 17) % 17
    c = [1] + [0]*a
    for i in range(n):
        y = int(i < j) - mean
        for s in range(a, 0, -1):
            c[s] = (c[s] + y*c[s-1]) % 17
    return c[a]

def difference(n, a):
    return sum((-1)**(a-j)*comb(a,j)*evaluation(n,a,j)
               for j in range(a+1)) % 17

cases = [(3,2,6),(4,2,13),(3,3,8),(4,3,13),(4,4,1),
         (2,2,9),(3,3,8),(4,4,1),(5,5,11),(6,6,2),(7,7,16),(9,8,13)]
for n,a,expected in cases:
    assert formula(n,a) == difference(n,a) == expected
~~~

The bounds constrain possible switches. They do not show that a
translation-transversal SQS(20) or $S(15,16,32)$ exists.

