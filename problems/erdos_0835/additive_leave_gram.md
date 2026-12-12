# An exact obstruction to completing an additive finite core

Use the notation of [the finite-leave criterion](cyclic_finite_leave.md).
For a prime $p$, consider all distinct zero-sum quadruples of $\mathbb Z/p$.
A finite triple belongs to the leave if and only if its forced fourth point
$-\sum t$ already belongs to it. In any extension to an SQS($p+3$), every
such triple must be assigned one of three labels (its extra point).
If three leave triples share a pair, their labels must be distinct.
There is no translation assumption in this necessary condition.

Let $M$ have one 0–1 incidence row per such pair, over $\mathbb Q$. If the
labels exist, put $z_t\in\{1,\omega,\omega^2\}$ at every triple, where
$\omega$ is a primitive complex cube root of unity. Then $Mz=0$ and
$|z_t|^2=1$. If $U$ is a rational basis of the kernel, both the real and
imaginary parts of $z$ are real linear combinations of its columns.

To certify impossibility, it suffices to give integer weights $w_t$ such
that every two kernel basis vectors $u,v$ satisfy
$\sum_t w_t u_t v_t=0$, but $\sum_t w_t\ne 0$. The basis identity extends
bilinearly to the real kernel. Applying it to the real and imaginary parts
of $z$ would give $0=\sum_t w_t|z_t|^2=\sum_t w_t$, a contradiction.
This also rules out any unit-modulus complex solution of $Mz=0$.

For $p=17$ the weights are constant on multiplicative scaling orbits.

| Least sorted representative | Weight |
| --- | ---: |
| 0,1,8 | 21 |
| 0,1,16 | −10 |
| 1,2,7 | −1 |
| 1,2,12 | 0 |
| 1,2,13 | −127 |
| 1,3,12 | 124 |
| 1,3,15 | 0 |
| 1,4,11 | 0 |

The weighted sum is 192. The independent [exact checker](scripts/check_additive_gram.py)
uses only rational Gaussian elimination and verifies the 36 unordered
basis-pair identities. It also checks certificates for $p=11,13,19$.
The negative control changes one weight by 1 and is rejected.

| $p$ | Leave triples | Pair rows | Nullity over $\mathbb Q$ | Weighted sum |
| ---: | ---: | ---: | ---: | ---: |
| 11 | 45 | 40 | 5 | 60 |
| 13 | 66 | 60 | 6 | 108 |
| 17 | 120 | 112 | 8 | 192 |
| 19 | 153 | 144 | 10 | −702 |

The subgroup argument in the finite-leave note now excludes the additive
core in any finite abelian group of odd order divisible by at least one of
11, 13, 17 or 19. This statement concerns the additive construction, not
arbitrary SQSs or arbitrary cyclic large sets.

No Lean formalization is claimed. The exact calculation is separate from
the ternary enumeration in the finite-leave note.
