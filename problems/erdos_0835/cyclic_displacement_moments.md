# The first-moment displacement system is always consistent

Let $p$ be an odd prime, $1\le t\le p-2$, and let $C_p$ act on
$V=\mathbb F_p\sqcup F$, where $|F|=t$, by translation on the finite part
and pointwise fixation on $F$. A cyclic large set of $S(t,t+1,p+t)$
would be obtained by choosing exactly one block per translation orbit
in a base design. Every block orbit is free. Every orbit of $t$-sets
other than $F$ is free.

Choose a representative per block orbit and write $x_B\in\mathbb F_p$
for the displacement of its selected base block. For the representative
$T$ of a free $t$-set orbit, write each of its $p$ extensions as $B+s$
using the representative of the corresponding block orbit. That
extension lies in color $s-x_B$, where color $c$ means the translate
of the base by $c$. These $p$ values must be all different. The condition
at $F$ is automatic, because its extensions constitute one block orbit.
Several extensions of $T$ can use the same variable with different
offsets. Retain all multiplicities.

The first-moment equation in row $T$ is
$$
     \sum_{(B,s)} x_B=\sum_{(B,s)} s.
$$
The second moment gives the additional condition
$\sum_{(B,s)}(x_B-s)^2=0$ for $p\ge5$; the exact system is the
all-different constraint, not either of these linear or quadratic
relaxations.

## General rank proof

The coefficient matrix $M$ has a row for each free $t$-set orbit and a
column for each block orbit. Its entry counts the faces of the chosen block
representative in the corresponding $t$-set orbit. Indeed, such a face moves
to the chosen $T$ by a unique translation and yields the corresponding
extension of $T$; the inverse operation subtracts its extension offset.

Suppose a row relation is given. Extend its orbit coefficients to a function
$f$ on the $t$-sets of $V$ and assign $f(F)=0$. Then for every $(t+1)$-set
$B$ we have $\sum_{T\subset B,\ |T|=t} f(T)=0$. This forces $f=0$.
To see it, induct up from sets of size $t+1$ to sets of size $2t+1$:
adding all equations on the immediate subsets of an $m$-set yields
$(m-t)\sum_{T\subseteq B, |T|=t} f(T)=0$, and $1\le m-t\le t+1<p$.
Now fix a $t$-set $A$ and place it inside a $(2t+1)$-set $X$; such an $X$
exists since $p+t\ge2t+1$. The sum
$$
\sum_{R\subseteq A}(-1)^{|R|}
   \sum_{T\subseteq X\setminus R,\ |T|=t} f(T)
$$
is zero by the preceding induction. The coefficient of $f(T)$ is zero
unless $A\subseteq T$, in which case $T=A$ and the coefficient is 1.
Thus $f(A)=0$. The row relation is trivial.

Consequently $M$ has full row rank, and the linear system is consistent
for every choice of representatives, independently of whether a cyclic large
set exists. There is also a simple canonical witness: choose representatives
whose finite coordinates have sum zero (each has a nonzero number of finite
points, less than $p$). If $T$ has $r$ finite points, adding a fixed point has
translation offset zero; adding $y\in\mathbb F_p\setminus T$ has offset
$y/(r+1)$. Their sum is zero. In these coordinates the choice $x_B=0$
solves the first moment. It does not generally solve the second moment:
a row with finite part $\{a,-a\}$, $a\ne0$, has second moment
$-2a^2/9\ne0$ at the zero solution, since $p\ge5$.

## Exact checks at p = 17

The [independent checker](scripts/check_displacement_ranks.py) constructs
the matrices both by extending $t$-sets and by deleting a point from
each block representative, then performs elimination over $\mathbb F_{17}$.

| Design | Columns | Rows | Rank | Augmented rank | Left nullity |
| --- | ---: | ---: | ---: | ---: | ---: |
| $S(3,4,20)$ | 285 | 67 | 67 | 67 | 0 |
| $S(4,5,21)$ | 1,197 | 352 | 352 | 352 | 0 |

Maximal multiplicity per row is 2 in 35 of the 67 first rows and in
92 of the 352 second rows. The remaining rows have no repeats.
These are constraints common to cyclic candidates, not an obstruction
to existence. No Lean formalization is claimed.
