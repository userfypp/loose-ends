# A signed translation-transversal solution at every prime parameter

**Result.** Let \(p\) be prime and \(1\le s<p\). Let \(X\) have \(p+s-1\) points and \(g\) be a \(p\)-cycle fixing the other \(s-1\) points. There is an **integer** weight \(x(A)\) on every \(s\)-subset, possibly negative, with simultaneous exact equalities
\[
 \sum_{A\supset R} x(A)=1\quad(|R|=s-1),\qquad
 \sum_{i=0}^{p-1}x(g^i A)=1\quad(|A|=s).
\]
This is an integer signed base; all of its translates give a signed partition with a signed Steiner class in every colour. In particular these equations have an integer solution for the **original** parameters \(p=17,s=16,|X|=32\), as well as all of their fixed-point derivatives. This rules out infeasibility certificates that depend *only* on the consistency of these linear equations over the integers or modulo a modulus. It does **not** rule out an argument using additional equations from the Boolean restriction. Nonnegativity is the entire missing condition: on a block orbit the sum is one, so nonnegative integer entries would have to be one 1 and otherwise zero. No such nonnegative solution is asserted.

**Proof.** On integer functions on either layer write \(g f(A)=f(g^{-1}A)\) and \(N=1+g+\cdots+g^{p-1}\). Let \(D\) sum incident upper-layer weights over all blocks containing a given lower-layer set, so \(Dg=gD\). The constant vector \(\mathbf1\) on blocks satisfies \(D\mathbf1=p\mathbf1\) and \(N\mathbf1=p\mathbf1\).

All block orbits have length \(p\): there are only \(s-1\) fixed points and an invariant set containing any moving point must contain the full \(p\)-cycle. Choose the 0/1 selector \(r\) of one block in each orbit, so \(Nr=\mathbf1\). Then \(z=Dr-\mathbf1\) satisfies \(Nz=DNr-p\mathbf1=0\). On any moving row orbit, this says the sum of its integer entries is zero; on a fixed row, its entry is zero. Thus \(z=(g-1)u\) for an integer row vector \(u\): take minus successive partial sums on each cycle, which close up because the cycle sum vanishes. No division by \(p\) is used.

There is an explicit integral map \(H\) from rows to blocks with \(DH=s!\,\mathrm{id}\). For each row \(R\), choose a set \(Y_R\supset R\) of size \(2s-1\); this is possible since \(s<p\). On unit row vector \(e_R\), define
\[
 (He_R)(A)=
 \begin{cases}
 (-1)^{s-1-j}j!(s-1-j)!, & A\subset Y_R,\ j=|A\cap R|,\\
 0, & A\not\subset Y_R.
 \end{cases}
\]
For a row \(S\not\subset Y_R\) no extension contributes. For \(S\subset Y_R\), \(j=|S\cap R|<s-1\), there are \(s-1-j\) contributing extensions with intersection size \(j+1\) and \(j+1\) with intersection size \(j\). The two factorial terms cancel. When \(S=R\), there are \(s\) extensions of weight \((s-1)!\), so the output is \(s!\). This proves the claimed identity without using a theorem on integral designs.

Now put \(y=s!r-(g-1)Hu\). Since \(N(g-1)=0\), \(Ny=s!\mathbf1\), while
\[
 Dy=s!Dr-(g-1)DHu=s!\bigl(Dr-(g-1)u\bigr)=s!\mathbf1.
\]
As \(p\nmid s!\), choose integers \(a,b\) with \(as!+bp=1\). Then \(x=ay+b\mathbf1\) satisfies both required equalities over the integers. This proves the theorem.

**Complement symmetry at (p=17,s=16).** More generally at the even
middle layer (s=p-1), subtract (1/p) from every block weight. The
resulting function has sum zero over extensions of every proper subset,
by summing the ((s-1))-set equations. Inclusion–exclusion on the
subsets of a given (s)-set (B) now shows that the sum over blocks
disjoint from (B) is ((-1)^s(x(B)-1/p)). The only such block is
(B^c). Thus the signed solution already obeys (x(B)=x(B^c)).

**What the proof does not linearise.** The conclusion concerns weights on blocks, not arbitrary prescribed colours, local Latin squares, products of colour variables, or constraints introduced by choosing one phase per orbit. In particular, row moments of higher degree in a cyclic colour-phase parameter need not follow from a signed solution. Also, the translated classes are permuted by \(g\); the theorem does not posit one Steiner class fixed by \(g\). Such a fixed genuine class would be impossible already at the invariant row consisting of the \(s-1\) fixed points: the \(p\) extensions are one orbit and cannot contain exactly one fixed-class block.

**Reproduction.** Run `python3 scripts/check_signed_transversal.py` (Python standard library). It explicitly constructs weights for eight small or derived instances, verifies every incidence and orbit sum and checks complement invariance at even middle layers. At \(p=17,s=4\) it tests all 1,140 triples and all 285 block orbits. The full \(s=16\) table is not materialized: the proof applies symbolically without enumerating its 601,080,390 blocks. No Lean formalization or originality claim is made.

## Regular actions of groups of coprime order

The same argument works for any finite group \(G\) of order \(n>1\) coprime
to \(s!\), acting regularly on \(n\) moving points and fixing \(s-1\)
extra points. No primality or commutativity is required. Each nonidentity
element has order greater than \(s\) and its moving cycles have that length.
Hence all block orbits are free and \(D\mathbf1=n\mathbf1\).
Replace \(N\) by \(\sum_{g\in G}g\). If \(Nz=0\), the entries of \(z\)
sum to zero on every row orbit, because each row in the orbit appears
with the same positive stabilizer multiplicity. On each row orbit with
representative \(R\), express such a vector as an integer combination
of differences \(e_{gR}-e_R=(g-1)e_R\). Thus
\(z=\sum_g(g-1)u_g\) with integral \(u_g\). The same \(H\) is available
since \(n>s\); set \(y=s!r-\sum_g(g-1)Hu_g\) and combine \(s!\) with
\(n\) by Bézout. This gives a signed base with sum one per orbit and all
the exact incidence sums. This corollary has no implication of a
nonnegative solution.

For the terminology and classical signed-design context, see
[Ghorbani et al., The vector space generated by permutations of a trade or a design](https://www.sciencedirect.com/science/article/pii/S0097316524001080).
The signed simplex of translated classes here is required to satisfy the
extra prescribed orbit-sum equations. No priority claim is made.
