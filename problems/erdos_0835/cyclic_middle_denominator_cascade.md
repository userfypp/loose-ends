# Sequential integrality tests for the central slice

At $k=16$, assume the central slice $X_8$ is integral and satisfies the [centered Johnson condition](cyclic_middle_layer.md). Test the layers in increasing order. If all layers below $r$ are integral, the reduced denominators in $X_r$ divide

$$1,\quad1,\quad7,\quad3,\quad5,\quad10,\quad3 \qquad(r=1,\ldots,7).$$

These are conditional upper bounds, not assertions that fractions always occur. They do not prove that a [Boolean seam cover](cyclic_middle_seam.md) automatically lifts. The first nontrivial test has an [exact description by sixteen congruences](cyclic_middle_layer_three.md).

### Modular slice lemma

Let $z$ be a function on the $h$-sets of an $n$-set, valued in $\mathbb Q/\mathbb Z$, with all $b$-set upper sums zero and all proper lower incidence sums zero. Assume $n\ge b+h$. For $0\le t\le h$, let
$$
 g_t=\gcd\left(\binom{b-t}{h-t},\ \binom{n-u-t}{h-u}\ (t\le u<h)\right).
$$
Then $(\prod_{t=0}^h g_t) z=0$. To prove this, choose $t$ maximal such that some alternating $t$-swap difference of $z$ is nonzero. This is the signed sum over the $2^t$ choices of one endpoint in each of $t$ disjoint ordered pairs, filled out by $h-t$ common points outside those pairs. For those fixed ordered pairs the difference is constant as the common points vary: replacing one common point with another produces a $(t+1)$-difference, zero by maximality, and the Johnson graph on the common points is connected. Call this constant $c$. Apply the same swaps to a zero upper sum on a $b$-set. Terms containing neither endpoint of one pair cancel; the terms left have one chosen endpoint per pair, giving $\binom{b-t}{h-t}c=0$. Apply the swaps to a zero lower sum at each $u$-set, $t\le u<h$. Terms containing both endpoints of some pair cancel, hence $\binom{n-u-t}{h-u}c=0$. Thus every $t$-difference has order dividing $g_t$. Multiply by $g_t$ and descend. This also covers $t=0$ (constant functions).

Apply this with $z(H)=X_r[R,H]\bmod1$ for each finite $r$-set $R$, $n=15,b=7,h=r-1$. The upper sums are integers by the direct central inversion equation. All proper lower sums are integral by the lower-layer induction hypothesis: for $u<h$ the upper intertwiner written with divided powers gives
$$
 X_r (W^F_{u,h})^\mathsf T=(-1)^{h-u}(W^O_{u+1,r})^\mathsf T X_{u+1}
  +\frac{\binom{15-u}{h-u}-(-1)^{h-u}\binom r{u+1}}{17}J .
$$
The offset is an integer by $\binom{15-u}{h-u}\equiv(-1)^{h-u}\binom r{u+1}\pmod{17}$. For $h=0,\ldots,6$, the nonunit $(t,g_t)$ are respectively
$$
 \varnothing,\quad\varnothing,\quad(0,7),\quad(1,3),\quad(2,5),
 \quad(1,5),(3,2),\quad(1,3),(4,3).
$$
In the last line the product 9 combines with the unconditional bound 210 proved below, giving $\gcd(9,210)=3$. All other entries give exactly the asserted upper bounds without taking any gcd. Independently, for $r=2$ the 7-subset sums of its row give a common fractional part $c$ with $7c=0$, and its fixed down-sum gives $15c=0$, so that row is integral.

### An unconditional two-sided bound

Complementation makes $X_9$ integral as well. Fix a row of $X_r$ and
write $h=r-1$. Its up sums to sets of size $7$ and $8$ are integers.
Indeed, for $b=7,8$ the divided-power incidence identity expresses the
$b$-set sum as $(-1)^{b-h}$ times the sum over moving $(b+1)$-sets
containing the row index, plus the offset
$\bigl(\binom b h-(-1)^{b-h}\binom{17-r}{b-h}\bigr)/17$.
The offset is integral by the negative-upper-index binomial congruence
modulo 17.

For a fixed $a$-set $A$, let $S(A)$ be the sum of the entries indexed by
$h$-subsets of $A$. Sum the $b$-set equations over the $b$-subsets of $A$.
Then $\binom{a-h}{b-h}S(A)$ is integral. Use the convention
$\binom uv=0$ for $v>u$, so this is still true if $a<b$. The denominator
of $S(A)$ thus divides the gcd of these two binomial coefficients.
To isolate the entry indexed by $H$, choose a $(7+h)$-set $U$ containing
$H$ and apply $\sum_{T\subseteq H}(-1)^{|T|}S(U\setminus T)$: exactly the
entry indexed by $H$ remains. The lcm over $7\le a\le7+h$ of the gcds
gives the unconditional bounds $1,1,7,21,35,70,210$ on layers 1 to 7.
These use only integer central weights, not the Boolean condition.

The accompanying script reproduces both numerical tables:
`python3 scripts/check_middle_denominator_cascade.py`.
