# One-shot integer test on the middle slice

This supplements the central Johnson-intertwiner and Boolean-propagation theorem. It does not claim existence or nonexistence of a colouring. In particular nothing here assumes the entries away from the middle are nonnegative.

Write \(p=2m+1\) prime, with \(|O|=p, |F|=p-2\), and let \(W^B_{a,b}\) be the ordinary (unweighted) subset-inclusion matrix from \(b\)-sets to \(a\)-sets on \(B\). Suppose the central matrix \(X_m\) is integral and satisfies the affine Johnson equation, so it has a unique rational incidence lift. In layer \(r\le m\), put \(d=m-r, b=m-1,h=r-1\). Then
\[
 X_r W^F_{h,b}=G_r=(-1)^d W^O_{r,m}X_m+
 \frac{\binom{m-1}{r-1}-(-1)^d\binom{p-r}{d}}{p}\,J.
\]
Indeed, iterate the centered downward equations exactly \(d\) steps: multiplicity of each saturated chain is \(d!\) on either side, leaving these *unweighted* inclusion matrices. The all-ones term follows from the two binomial row and column sums. The offset is integral because \(d<p\), so \(\binom{p-r}{d}\equiv (-1)^d\binom{r+d-1}{d}=(-1)^d\binom{m-1}{r-1}\pmod p\).

**Congruence criterion.** The whole lift is integral if and only if, for every \(1\le r<m\), finite \(r\)-set \(R\), and subset \(A\subseteq F\) with \(b\le |A|\le b+h\), the integer
\[
  \sum_{\substack{J\subseteq A\\ |J|=b}}G_r[R,J]
\]
is divisible by \(\binom{|A|-h}{b-h}\). To see this, sum the inclusion equation for all \(b\)-sets \(J\subseteq A\). Each lower \(h\)-set in \(A\) occurs \(\binom{|A|-h}{b-h}\) times, so the quotient is exactly \(P(A)=\sum_{H'\subseteq A, |H'|=h}X_r[R,H']\). Necessity follows. Conversely, for any \(h\)-set \(H\), choose \(Y\supseteq H\) of size \(b+h\). (This size is available on \(F\).) Then \(\sum_{S\subseteq H}(-1)^{|S|}P(Y\setminus S)=X_r[R,H]\): the coefficient of an \(h\)-set \(H'\subseteq Y\) is \((1-1)^{|H\setminus H'|}\). Thus the divisibilities force all lower weights integral, and complements give the upper weights. This also supplies a direct reconstruction; there is no recursive denominator accumulation.

In particular, for any integral central matrix as above, before any congruence is imposed, every rational weight in layer \(r\) has reduced denominator dividing
\[
 L_{b,h}=\mathop{\mathrm{lcm}}_{s=0}^h \binom{b-s}{h-s}.
\]
At \(p=17, b=7\), for \(r=1,2,3,4,5,6,7\) these are respectively \(1,7,42,105,140,210,420\). Hence the *entire* lift is already in \((1/420)\mathbb Z\); this is an upper bound, not a sharpness claim under Boolean constraints.

Together with the middle-slice theorem, the original cyclic problem is exactly equivalent to a **middle-only** formulation: binary \(X_m\), binary finite shadow \(W^O_{m-1,m}X_m\), the affine Johnson equation, the displayed integer congruences, and one representative per middle translation orbit. No variables in the other layers, floating-point reconstruction, or sign tests are required in this formulation. One can equivalently use the earlier real nonnegative-lift formulation instead of the congruence and shadow checks.

**The central integer condition alone is insufficient in the linear system.** At \(p=17,m=8\), add to any integral signed base's central matrix the integer perturbation \(Z_8(R,J)=\mathbf1_{a\in R}-\mathbf1_{b\in R}\) for two distinct moving points \(a,b\), independent of \(J\). It has zero translation norm. The finite degree-one Johnson eigenvalue plus one equals the fixed constant eigenvalue, so it satisfies the homogeneous central Johnson equation. At layer seven its unique induced perturbation is \(Z_7(R,H)=-(9/7)(\mathbf1_{a\in R}-\mathbf1_{b\in R})\): summing \(Z_8\) over the ten completions of a seven-set gives nine times the same difference, and the inclusion sum across the seven fixed six-subsets gives the factor seven. Thus the rational lift of this integral, orbit-valid central slice is *not* integral. This is a linear-lattice counterexample only: the perturbed middle matrix is not asserted binary or packing-valid. It neither disproves automatic integrality under those extra conditions nor excludes \(k=16\).
