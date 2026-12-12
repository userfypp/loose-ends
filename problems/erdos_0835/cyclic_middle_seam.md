# The cyclic middle layer as a total perfect code

Let $p=2m+1\ge5$ be prime, and split the $2p-2$ points into a moving
set $O=\mathbb F_p$ and a fixed set $F$ of size $p-2$. Use the indexing
of [the middle-layer reduction](cyclic_middle_layer.md): a central block
is $(Q,J)$ with $Q\in\binom Om$, $J\in\binom F{m-1}$, and denotes
$Q\cup(F\setminus J)$.

Let $G=KG(2m+1,m)\mathbin\square KG(2m-1,m-1)$, the Cartesian
product of the two odd graphs. The relation below gives an exact
reformulation of the middle Boolean relaxation as a total perfect code
(a subset meeting every open neighborhood exactly once). It does not
remove the need for an integral lift to the full design.

## One family of exact-cover equations

Let $X$ be the Boolean middle-layer matrix. Its centered Johnson
equations are equivalent to the single family
[
  K_O X + X K_F=\mathbf1,
]
where $K_O,K_F$ are the disjointness adjacency matrices. Indeed on a
harmonic degree $j$ in level $s$ of a $(2s+1)$-set, the adjacency
eigenvalue is $(-1)^j(s+1-j)$. This follows by counting supersets
disjoint from the row and using inclusion–exclusion and the vanishing
lower sums of a degree-$j$ harmonic function. The two eigenvalues
cancel if and only if $j=\ell+1$, by equality of the magnitudes;
the signs then cancel automatically. These are precisely the
degree pairs allowed by the centered Johnson identity. Centering
$X$ at $1/p$ changes the right side to zero because
$G$ has degree $(m+1)+m=p$.

The usual binary moving-shadow constraint follows from these equations
with no integrality assumption on the lower layers. If two selected
moving $m$-sets in the same column share an $(m-1)$-set, their union
has size $m+1$. Its complement is an $m$-set whose row then receives
at least two contributions from $K_O X$. The fixed shadow is
likewise binary: in the same row, two selected fixed $(m-1)$-sets
sharing an $(m-2)$-set have union size $m$, so the complement yields
two contributions from $X K_F$.

Thus a Boolean total perfect code in $G$ selecting one vertex per
translation orbit gives the same relaxation as the central Boolean
matrix with the separate shadow, Johnson and orbit constraints.
It gives a solution of the original cyclic problem exactly if its
unique incidence lift is integral (equivalently, nonnegative).
The equivalence imports the unique-lift and energy arguments above.
The open-neighborhood terminology agrees with
[Peterin et al.](https://dmtcs.episciences.org/en/articles/1503).

## Phase form with just one row per orbit

Equivalently assign a phase $f(Q,J)\in\mathbb F_p$ such that
$f(Q+t,J)=f(Q,J)+t$. The zeros form the candidate code; the condition
is that every open neighborhood is rainbow in phases. To see the
converse, translate a neighborhood with its root to obtain one
occurrence of each phase from the code equation. Checking one root
per orbit suffices by equivariance. At $p=17$ this is $9{,}202{,}050$
rows of $17$ terms each (as many rows as phase variables), with
an integral-lift test still outstanding.

There is also a polynomial version. Require the sums of powers
$1,\ldots,m$ of the phases in each representative neighborhood to
vanish in $\mathbb F_p$. By the
[half-moment criterion](cyclic_half_moment_criterion.md), each such
neighborhood, and hence by the binomial theorem each translate,
is monochromatic or rainbow. A monochromatic neighborhood
propagates from $(Q,J)$ to any $(Q',J')$ with $Q\cap Q'=J\cap J'=\varnothing$,
since they have the two distinct common neighbors $(Q,J')$ and $(Q',J)$.
The propagation graph is the direct product of the two odd graphs.
Each is connected (a Johnson swap is a length-two walk) and
nonbipartite (the successive $s$-point intervals with start $is$
modulo $2s+1$ form a cycle of odd length in $KG(2s+1,s)$).
Their direct product is connected: walks in its two factors can be
given a common length by backtracking and, if necessary, changing
parity using a detour around an odd cycle. Hence one monochromatic
neighborhood would force every neighborhood to have the same color,
contrary to cyclic phase equivariance. This proves equivalence to
the rainbow constraints before the integral-lift test.

## No additive separation of the two coordinates

For any prime $p\ge5$, there is no seam-rainbow phase function of
the form $a(Q)+b(J)$, even without requiring translation equivariance.
In fact the multiset of the $m+1$ horizontal differences
$a(Q')-a(Q)$, for $Q'\cap Q=\varnothing$, and the multiset of the
$m$ vertical differences $b(J')-b(J)$, for $J'\cap J=\varnothing$,
must partition $\mathbb F_p$ for every $(Q,J)$. Thus each horizontal
difference set is one constant set $H$ of size $m+1$, independent of $Q$.
For a primitive complex $p$th root $\zeta$, the nonzero vector
$Q\mapsto\zeta^{a(Q)}$ is then a $K_O$ eigenvector with eigenvalue
$\sum_{h\in H}\zeta^h$. This eigenvalue must be an integer by the
odd-graph spectrum. But for prime $p$, an integer sum of distinct
$p$th roots must use either all or none of the nonzero exponents:
subtract the integer and use the minimal polynomial
$1+z+\cdots+z^{p-1}$. The allowed sizes are $0,1,p-1,p$, none of
which equals $m+1$ for $p\ge5$. This only excludes a separable ansatz,
not general phase functions.

## Small controls

`python3 scripts/check_middle_seam.py` enumerates labeled seam covers
with the cyclic orbit constraint. At $p=3$, interpreting disjointness
of two empty fixed sets as the factor's one loop, there are three
(labeled translations of the one trivial solution). At $p=5$ and
$p=7$ there are none. These controls do not assert anything about
existence at $p=17$.
