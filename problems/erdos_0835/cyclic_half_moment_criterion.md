# An exact half-moment criterion for the middle layer

Let $p$ be an odd prime. A list of $p$ elements of $\mathbb F_p$ for which
the first $(p-1)/2$ positive power sums vanish is either constant or a
permutation of $\mathbb F_p$.

**Proof.** Write $r=(p-1)/2$. Newton's identities (the denominators up to
$r$ are invertible) show that the monic product $F(X)$ with the listed
roots, counting multiplicity, is $X^p+g(X)$ with $\deg g\le p-r-1$.
If $F'=0$, then $F=X^p+c$ and its roots are all equal. If $g=-X$, then
$F=X^p-X$ and every element is a root once. Otherwise the $m$ distinct
roots in the list are roots of the nonzero polynomial $g(X)+X$, so
$m\le p-r-1$. Each root of multiplicity $e$ contributes at least $e-1$
to $\deg F'=\deg g'$, so $p-m\le p-r-2$, i.e. $m\ge r+2$. These
bounds are incompatible. This proves the claim.

## Application to Erdős #835

Put $k=p-1$. For a function $f$ on the $k$-subsets of a $2k$-set taking
values in $\mathbb F_p$, let $D$ sum a function over the $k$-sets
containing each $(k-1)$-set. Then the following are equivalent:

1. $f$ is a colouring with property $P(k)$.
2. $f$ is nonconstant and $D(f^j)=0$ for $j=1,\ldots,(p-1)/2$.

The necessity holds because each row must see all field elements. For
sufficiency, the first-moment condition $Df=0$ implies $f(B^c)=f(B)$ on
this even middle layer. Indeed the sums over extensions of every proper
subset vanish by counting the $(k-1)$-subsets through it, and
inclusion–exclusion on subsets of $B$ gives
$f(B^c)=(-1)^k f(B)=f(B)$. This uses only division by integers at most
$k<p$. Thus both the stars of $(k-1)$-sets and the tops of $(k+1)$-sets
are either constant or rainbow, by the list lemma and complementation.

A constant star forces any incident top to be constant, and conversely:
the two families share two $k$-sets when the lower set lies in the upper
one, so one cannot be rainbow if the other is constant. The incidence
graph between the lower and upper sets is connected: lower sets
differing in one point lie in a common upper set, and such moves connect
all lower sets. If any row were constant, all rows would be constant
with the same value by propagation, making $f$ constant. Hence all
rows are rainbow, as required.

In the original cyclic problem the relation $f(gB)=f(B)+1$ already
ensures nonconstancy. At $p=17$ this is an exact formulation with the
first **eight** power equations at each star. In a standalone derived
design such as SQS(20), the same list lemma applies, but this
complement propagation does not: a separate nonconstancy test is
needed per row unless different prescribed offsets already force it.
Missing at the linear-equation level are these actual powers of a
single phase function; a signed solution imposes no such identity.

The number eight is sharp for the **single-row lemma** at $p=17$:
the multiset
`0,0,1,1,2,3,3,4,4,6,6,10,10,11,11,15,15`
is neither constant nor rainbow and has its first seven power sums
zero in $\mathbb F_{17}$. For a complete check of the boundary, any such
exception must have nine distinct roots, by the same two degree bounds.
If $A$ is their monic root polynomial and $B=(X^{17}-X)/A$, then
$F=X^{17}-X+cA=A(B+c)$ for some $c\ne0$, because $g+X$ vanishes on the
nine roots and has degree at most nine. It suffices to check all
$\binom{17}{9}$ sets of distinct roots and constants $c$ for which
$B+c$ splits on those roots with multiplicity. The
[checker](scripts/check_half_moment_boundary.py) finds 68 exceptions,
including the example above. This does not claim optimality of the
eight equations for the *coupled* design problem, and it is not an
existence result. No Lean formalization is claimed.
