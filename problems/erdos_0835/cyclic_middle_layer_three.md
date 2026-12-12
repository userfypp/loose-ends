# The first integrality obstruction at the cyclic middle layer

Use the notation of [the middle-layer reduction](cyclic_middle_layer.md)
at $p=17$. Take any integer central matrix $X_8$ satisfying the centered
Johnson identity, and its unique rational incidence lift. This note does
not assume that $X_8$ is Boolean or satisfies cyclic orbit constraints.

**Result.** Layers $X_1,X_2$ are integral. There is a unique
$v\in\mathbb F_7^{17}$ with $\sum_{x\in O}v_x=0$ such that
[
  7X_3(R,H)\equiv\sum_{x\in R}v_x\pmod7
  \qquad \bigl(R\in\tbinom O3,\ H\in\tbinom F2\bigr).
]
In particular $X_3$ is integral precisely when 16 explicit congruences
hold. All possible $v$ occur in the signed relaxation, even with orbit
sums one. It is not known here whether a Boolean central code forces
$v=0$.

## Incidence sums used below

Work first in $\mathbb Q/\mathbb Z$. The fixed-coordinate up sums to
7-sets vanish in each row of $X_r$, $r\le7$. The moving-coordinate up
sums to 8-sets vanish in each column. These follow by iterating the first
and second, respectively, of the two incidence recursions in
[the middle-layer reduction](cyclic_middle_layer.md); iteration of
the centered recursion followed by division by the number of flags
gives ordinary inclusion sums. The same fixed up sums vanish to 8-sets
using the integral layer $X_9$, the complement of $X_8$.
If $X_{r-1}$ is integral, both one-step down sums of $X_r$ vanish too.

For $r=1$ the first fixed up sum is the entry itself. For $r=2$, fix
a moving pair and let $a_i$ be the residues in its 15 columns.
All 7-sums vanish, so exchanges make all $a_i=c$, with $7c=0$.
The fixed down sum gives $15c=0$, so $c=0$.

## Classifying the third layer

Fix a moving triple and view the third layer as a function $y_{ij}$
of a fixed pair. For four distinct fixed points $i,i',j,j'$, take the
mixed difference of the four 7-set sums formed by adding
one from each pair to the same 5-set avoiding the four. The only
surviving terms give
$y_{ij}-y_{i'j}-y_{ij'}+y_{i'j'}=0$.
Thus $y_{ij}=u_i+u_j+C$: the difference between adjacent pair values
depends only on the two exchanged points, and these differences add
along exchange triangles using one common point. Subtract the resulting
point function; the remaining function on pairs is constant by Johnson
connectivity.

Exchanging $i,i'$ in a 7-set up sum gives $6(u_i-u_{i'})=0$.
Exchanging them in a one-point down sum gives
$13(u_i-u_{i'})=0$. Thus $y_{ij}$ is constant, say $c_R$.
The two types of sums now give $21c_R=14c_R=0$. Write
$a_R=7X_3(R,H)\bmod 7$, independent of $H$.

For four distinct moving points $i,i',j,j'$, do the same mixed
difference of 8-set up sums using a fixed 6-set avoiding them.
This is the sum, over its points $z$, of the mixed differences
$\Delta(z)=a_{ijz}-a_{i'jz}-a_{ij'z}+a_{i'j'z}$.
Exchanges of the 6-set show that $\Delta(z)$ is constant, and a
6-sum makes it zero in $\mathbb F_7$. Consequently the difference
between adjacent triples depends only on the two exchanged points:
change the common pair one point at a time. Exchange triangles with
a common pair then give $a_R=\sum_{x\in R}v_x+C$. Absorb $C$ into
$v$ by adding $C/3$ at every point. The moving down sum through
a pair $e$ is $\sum_xv_x+14\sum_{x\in e}v_x$, so $\sum_xv_x=0$.
Uniqueness follows by exchanging one point and using $3\ne0$ in
$\mathbb F_7$.

## Reading the obstruction directly from the middle layer

Fix any 9-set $A\subset F$. For each moving triple $R$, put
[
 N(R)=\sum_{B\in\binom A8}\sum_{Q\in\binom O9:\ R\subset Q}X_9(Q,B).
]
Iterating the centered incidence relation from layer 9 to layer 3
and using the layer-9 centering $1/17$ gives
[
 N(R)-1575=7\sum_{H\in\binom A2}X_3(R,H).
]
For the constant, each of the nine fixed sets $B$ contributes
$(\binom{14}{6}-\binom82)/17=175$. For the coefficient,
each fixed pair in $A$ occurs in $\binom76=7$ choices of $B$.
Modulo 7 the constant vanishes and $\binom92=36\equiv1$, giving
$N(R)\equiv\sum_{x\in R}v_x$.

For each $x\ne0$ choose any two distinct $u,w\notin\{0,x\}$.
The 16 tests
$N(\{x,u,w\})-N(\{0,u,w\})=0\pmod7$
are equivalent to $v=0$: they impose $v_x=v_0$ and the zero total
then implies $17v_0=0$ in $\mathbb F_7$.

Finally all obstructions occur with integer, orbit-valid signed
central weights. On top of an
[integral signed solution](cyclic_signed_transversals.md),
add the homogeneous central perturbation
$1_{a\in Q}-1_{b\in Q}$, independent of $J$.
Its translate sums are zero. At each downward step from layer $r$,
the coefficient changes by $-(17-r)/(r-1)$, by the first incidence
recursion (the degree-one moving down sum multiplies by $17-r$,
and the fixed up sum multiplies a constant by $r-1$).
From layer 8 to 3 the net coefficient is $-429/7$. Since $429$
is nonzero modulo 7, these perturbations generate the whole
zero-sum $v$ space. This sharpness argument does not preserve
Booleanity.
