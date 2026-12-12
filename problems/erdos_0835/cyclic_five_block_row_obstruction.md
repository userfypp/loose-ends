# The first unsupported rows need five selected blocks

For the cyclic SQS(20) exact-cover model, one translation orbit or
one prescribed triple has 17 admissible blocks before selections. Two
blocks conflict if they are in the same translation orbit or share a
triple. This note concerns loss of all options for **one** row; it does not
claim that four arbitrary compatible blocks extend jointly.

**Claim.** An outside selected block can block at most four options in
any row. Thus a compatible family of up to four selected blocks cannot
leave an uncovered row without an option. Five suffice.

For a prescribed triple $T$, an outside $B$ can remove at most two
options by sharing a triple: this occurs only if it already shares
two points with $T$, and the extending point lies in $B\setminus T$.
It can remove at most two more by belonging to the orbit of some
extensions of $T$. If the finite part of $T$ has size $r\ge1$,
the finite part of $B$ has at most $r+1$ points if such a conflict
is possible (the fixed part must include that of $T$). Three shifts
would force the union of three translates of the finite part of
$T$, whose size is at least $r+2$ by Cauchy–Davenport in
$\mathbb Z_{17}$. For a wholly fixed $T$, a block outside the row
cannot belong to the orbit of any option.

For a translation orbit row, an outside block $B$ does not belong to
that orbit. Let $s$ be the number of common fixed points. A blocked
translate must have finite overlap at least $3-s$. The sum of finite
overlaps over all shifts is the product of the two finite cardinalities.
For $s=2$ this gives at most four blocking shifts, and for $s=1$
at most $\lfloor9/2\rfloor=4$. For $s=0$ the bound is at most four
unless both blocks are wholly finite. In that case five blocked shifts
would use at least 15 of the 16 overlap incidences, so the support
of the finite difference set would have size at most six. This
contradicts the Cauchy–Davenport bound $4+4-1=7$. The case $s=3$
cannot occur for an outside block, because all blocks containing all
three fixed points form one orbit.

For sharpness let fixed points be 17, 18, 19. The following five
compatible blocks together leave no extension of $T=\{16,18,19\}$.
The right column lists the excluded extending points.

| Block | Excluded |
| --- | --- |
| 0,16,17,18 | 0,17 |
| 1,4,18,19 | 1,2,4,13 |
| 3,9,18,19 | 3,5,9,10 |
| 6,14,18,19 | 6,7,8,14 |
| 11,12,18,19 | 0,11,12,15 |

The last four have disjoint finite pairs with different unsigned
differences, and the first is compatible with each of them. The union
of the right column consists of all 17 possible extending points.
In particular, choosing just the last four forces the extension by
17; their symmetry images give more valid implications. Independent
computational checks found this witness and checked the at-most-four
bound on all 1,425 rows. This is a local fifth-order obstruction and
not a solution of the design problem.

The standalone witness check is `python3 scripts/check_five_block_row_obstruction.py`.
