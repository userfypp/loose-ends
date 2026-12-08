# Erdős #835: many links of an order-17 solution would have full binary rank

**Scope.** Assume that an original \(k=16\) solution has a point permutation of order 17. In one base color the 455 ways to hold twelve of the fifteen fixed points fixed give SQS(20) links. At least **210** have binary incidence rank 19 by a purely elementary proof; the starter packing check improves this to **266**. The existence of a cyclic SQS(20) transversal, and of the original solution, remain open.

## Setup and common links

Let \(F\) be the fixed set of size 15 and \(O=\mathbb Z/17\) the remaining orbit. Fix a base color and translate so that \(F\cup\{0\}\) is its block through \(F\). For each \(y\in F\), its blocks through \(F\setminus\{y\}\) other than that special block have remaining pairs forming a starter \(M_y\) on \(O\setminus\{0\}\). This is a perfect matching with one edge of each of the eight unsigned distances in \(\mathbb Z/17\): its translates partition all pairs of \(O\). Any shared edge of two starters would give two original blocks sharing a 15-set. Thus the 15 starters are disjoint. See [Proposition 13.1](https://github.com/userfypp/loose-ends/blob/1202451693c310c3236b1b22b3e73e2a32ed0048/problems/erdos_0835/research_notes.md#13-symmetries-of-order-k1-and-starters).

For \(T\in\binom F3\), let \(Q_T\) be the SQS(20) obtained by deriving at \(F\setminus T\). It has \(T\cup\{0\}\) as a block. Call a binary point labeling even if its sum on each block is zero. Rank 19 means that only constant labelings are even.

An STS(19) has at most one nonzero even labeling. A point labeled 1 pairs its other 18 points across the labels, via the triples through that point, so every nonzero even labeling has weight 10. If two distinct such labelings existed, their sum would also have weight 10. Their supports would intersect in five points, leaving four common zeros, closed under completion of pairs. No Steiner triple system on four points exists: at a point the other three would have to be paired. Thus the nonzero labeling is unique when present.

For each deficient \(Q_T\), choose a nonconstant even labeling \(f_T\), normalized by \(f_T(0)=0\). Its restriction to the link at 0 is a nonzero even labeling of an STS(19), so it has weight 10. Also \(f_T\) has even sum on \(T\). Hence its finite support \(W_T=\{x\in O:f_T(x)=1\}\) has size 8 or 10 and avoids 0.

If deficient triples \(T,T'\) share a pair, their quadruple systems share a common STS(19) link on \(O\cup(T\cap T')\), obtained by deriving at \(F\setminus(T\cap T')\) in the original system. Restrict \(f_T\) and add the constant \(f_T(x)\), where \(x\) is the removed point of \(T\). This is even on the STS triples, since adding \(x\) yields a block of \(Q_T\). It is nonzero by balance (neither constant can be obtained by deleting one point). Do the same for \(T'\). The resulting labelings agree by uniqueness. Evaluating at 0 identifies their two added constants, so the unadjusted restrictions agree. In particular \(W_T=W_{T'}\).

## Counting deficient triples

For any \(y\in T\), adjoining each edge of \(M_y\) to \(T\setminus\{y\}\) gives a block of \(Q_T\). Thus all edges of \(M_y\) cross the cut \(W_T\) exactly when \(f_T(y)=1\), and all stay within the sides otherwise.

* If \(|W_T|=10\), there are three within-side starters in the triple, and at most five such starters in the same factorization for this cut, because a vertex on the six-point side has five neighbors on its side. Each fixed-point pair belongs to at most three deficient triples with this cut.
* If \(|W_T|=8\), the triple has two crossing starters and one within-side starter. Let \(a,b\) bound the numbers of each type in the factorization. The elementary degree bounds are \(a\le 8\), \(b\le 7\). A mixed pair has at most \(a-1\) completions; a pair of crossing starters at most \(b\).

A pair of fixed points used by deficient triples is assigned a unique cut by the common link. Thus every pair has at most seven deficient completions and the total is at most \(7\binom{15}{2}/3=245\). This proves the elementary **210**.

For a fixed balanced cut with \(e\) deficient triples, they use at least \(2e/(a-1)+e/b\) distinct pairs, since each triple contains two mixed pairs and one crossing-crossing pair. If \(a<2\) or \(b=0\) there are no triples. For a ten-point cut the number of triples is no more than the number of pairs used.

## Packing verification and the bound 266

For each unsigned distance \(d\), exactly 15 edges of that distance remain after deleting 0. Each starter uses exactly one of them. If \(c_d\) cross an 8+8 cut, take \(a\le\min_dc_d\), \(b\le15-\max_dc_d\). Improve these bounds where needed by exhaustive pairwise disjoint packing of starters of the corresponding type.

The checker enumerates all 3,857 starters and 12,870 eight-point subsets, testing 992 nonexceptional cuts that need packing to certify the bound \(e\le(12/7)\cdot\#\text{pairs used}\). For the quadratic residue/nonresidue cut (the same unordered cut), exactly 33 internal starters exist and at most four are pairwise disjoint. This gives \(a\le8,b\le4\) and therefore \(e\le(28/15)q\) if this cut uses \(q\) fixed-point pairs, as well as \(e\le\binom82\cdot4=112\). The two descriptions of this unordered cut cannot be treated as separate exceptions: their crossing and within-side types are identical, so they have the same capacities and the same pool of eligible pairs. In fact a deficient triple for the exceptional unordered cut uses an even number of crossing points and the three possible pairs have exactly the same types regardless of which side supplies the ones. Count both together.

There are 105 fixed-point pairs in total. Let \(q\) be the number used by the exceptional cut. The total number of deficient quadruple systems is at most
\[
\min\{(28/15)q,112\}+(12/7)(105-q).
\]
It is increasing for \(q\le60\) and decreasing for \(q\ge60\), and at 60 it equals \(112+(12/7)45<190\). Thus at most 189 are deficient and at least \(455-189=266\) have rank 19.

Run [the accompanying checker](scripts/check_cyclic_link_rank.js) with Node.js, without dependencies. Expected counts: 3857 starters, 12870 cuts, 2 orientations of the one exceptional unordered cut, 992 normal cuts requiring exact packing. A second implementation canonicalized all cuts up to multiplication and complement, and obtained the same bounds.

**Search implication.** For the original order-17 problem one may relabel the fixed points so a designated SQS(20) link has rank 19. There is no need to finish ruling out all rank-deficient isolated transversals to use that reduction. To impose rank 19 in a solver, search for exact covers and reject a rank-deficient cover by adding a clause requiring some selected block odd on its computed nonconstant even labeling; repeat if needed. This is a necessary test for a potential lift, not a sufficient one. A blanket restriction to rank 19 is not valid for finding *all* isolated SQS(20) transversals.
