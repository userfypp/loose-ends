# The two-point semidefinite bound is exactly saturated for the cyclic SQS(20) search

Let \(V=\binom{\mathbb Z_{17}\sqcup\{\infty_0,\infty_1,\infty_2\}}4\). Join *distinct* blocks when they share three points or are in the same translation orbit. There are 4,845 vertices. A hypothetical orbit-transversal SQS(20) is exactly an independent set of 285 vertices: such a set meets each of the 285 orbits once, and its \(4\cdot285=1140\) different triples exhaust all triples. The graph itself has no assumed design.

**Theorem (exact computer-assisted certificate).** The Schrijver nonnegative theta bound \(\vartheta^-\), the usual Lovász theta bound, and the relaxation allowing nonpositive rather than zero entries on edges all have value **285**. A single rational witness also meets all the equations obtained by conditioning each of the 1,425 original exact-cover equations on every candidate block, with strict positivity on every compatible pair. Its covariance is positive definite on the entire 3,488-dimensional subspace allowed by the homogeneous linear constraints. This rules out the indicated global *two-point relaxations* as refutations. It does **not** prove that an independent set of 285 exists; higher-order tests remain open.

## Conditional matrix and orthogonal projection

The 1,425 cliques \(C\) here are the 1,140 triples (a clique consists of their 17 completions) and the 285 translation orbits (also size 17). Seek a symmetric conditional matrix \(Y\) with diagonal 1, zero for edges, \(0\le Y\le1\), and \(\sum_{A\in C}Y_{BA}=1\) for every \(B,C\). In joint probabilities its level-one marginal is \(\mu_A=1/17\), its second moment is \(Y/17\), and its covariance is \((Y-J/17)/17\), with \(J\) all ones. The complementary conditioning equations hold by subtracting from the marginals. Any actual solution yields these requirements by averaging its translates. The value 285 below is only a relaxation optimum.

Use integers \(a_0,\dots,a_4=(12,-39,182,-1365,21840)\) and form the symmetric integer kernel
\[
 K_{BC}=17a_{|B\cap C|}-\sum_{t\in\mathbb Z_{17}}a_{|B\cap(C+t)|}.
\]
It annihilates each translation clique by telescoping. For a triple meeting \(B\) in \(s\) points, there are \(4-s\) completions meeting it in \(s+1\) points and \(13+s\) meeting it in \(s\). The coefficients satisfy \((4-s)a_{s+1}+(13+s)a_s=0\), so all triple cliques are killed as well. Symmetry follows by reversing the translated intersection. The script additionally checks all 1,425 column sums of \(K\) on each representative row, \(K^2=485520K\) on every representative row and column, and \(\operatorname{tr}K/485520=3488\). The 16 row orbits here use \(\mathrm{AGL}(1,17)\times S_3\) and cover all vertices. Thus \(P=K/485520\) is an orthogonal projector. For completeness its range is the full joint kernel: the triple inclusion kernel on 4-subsets has dimension \(\binom{20}4-\binom{20}3=3705\), and a nontrivial translation has trace \(0-1=-1\) on it (zero fixed 4-sets, one fixed triple). Its invariant part has dimension \((3705-16)/17=217\), leaving 3488. Full row rank of the inclusion matrix follows, for example, by the alternating finite-subset inversion in the middle-layer notes; fullness is not needed for feasibility.

Write \(Y=(J+KWK)/17\), taking \(W\) symmetric, constant on each **unordered** pair orbit, and supported on normalizations and incompatible pairs. Then the homogeneous part of every conditional row equation vanishes automatically. On the fixed positions one needs \((KWK)_{BB}=16\) and \((KWK)_{BC}=-1\) for conflicting \(B,C\). There are 20,412 unordered pair orbits, of which 16 are diagonal and 457 conflict. For a fixed orbit \(s\) with representative \(i,j\), and column orbit \(u\), the integer coefficient is \(\sum_{(v,w)\in u}K_{iv}K_{jw}\), where the sum runs over the **ordered matrix positions** of that unordered orbit. A chosen 408-column support and 408-row principal minor are nonsingular modulo 1,000,003 after division by their common matrix factor. Rational reconstruction yields an exact \(W\) with common denominator of 1,644 decimal digits. The script independently multiplies back into **all 473 original fixed equations** with arbitrary-precision integers. No exact-rank claim about the full system is needed.

## Exact positivity and semidefiniteness

Round the nonzero weights of \(W\) to multiples of \(2^{-54}\), obtaining \(W'\). The checker verifies the exact rounding error against the rational weights. For every one of the 19,939 free pair orbit coordinates, the integer numerator of \(1+(KW'K)_{ij}\), at denominator \(2^{54}\), lies in
\[
 [16044843728344646,\;26324352763858224].
\]
The absolute numerator error after restoring \(W\) is at most \(\|K\|_\infty^2/2=24468985821312\); the bound follows by independently summing the absolute row entries on each kernel side and using the single-entry error bound. The interval stays strictly inside \((0,17\cdot2^{54})\). Thus \(Y\) satisfies \(0<Y_{ij}<1\) on every free orbit. All fixed entries were verified exactly, not by interval tests.

To certify PSD set \(E=10^{10}PWP-P\), and let \(E_g\) be the matrix obtained using \(W'\) and rounding its entries to multiples of \(g^{-1}=2^{-24}\). All these calculations use integer arithmetic. The exact maximum row sums of absolute values satisfy
\[
 g\|E_g\|_\infty=32973513,\qquad
 g^2\|E_g^2\|_\infty=74282807797929.
\]
There are at most 81 fixed positions per row (even counting positions with weight zero), and \(\|K\|_\infty=6995568\). Therefore
\[
 \delta=\frac{10^{10}\,6995568^2\,81}{485520^2\,2^{55}}+\frac{4845}{2^{25}}
 \ \ge\ \|E-E_g\|_\infty .
\]
Submultiplicativity gives
\[
 \|E^2\|_\infty\le\|E_g^2\|_\infty
       +2\|E_g\|_\infty\delta+\delta^2
 =\frac{70215311580840917951793942972935601}{248248970040791344501579260104802304}<0.283.
\]
Since \(E\) is symmetric, all its eigenvalues have magnitude at most \(\sqrt{0.283}<1\). On the range of \(P\), \(10^{10}PWP=I+E\) is positive definite; it vanishes on the orthogonal complement. Thus \(KWK\succeq0\), hence so is the claimed covariance and the one-plus-two-point moment matrix by its Schur complement. Integer overflow bounds for compressed products are verified explicitly in the checker.

## The theta-values

\(T=Y/4845\) is positive semidefinite, entrywise nonnegative, zero on conflicts, and has trace one. Its sum of entries is 285, since each conditional row totals 285 on the orbit cliques. This is feasible even for the strongest of the stated variants. Conversely, for any PSD \(T\) of trace 1 allowing \(T_{ij}\le0\) on edges, write \(T_{ij}=\langle v_i,v_j\rangle\). Partition into the 285 translation cliques \(C\):
\[
 \sum_{ij}T_{ij}=\big\|\sum_i v_i\big\|^2
 \le 285\sum_C\big\|\sum_{i\in C}v_i\big\|^2
 \le 285\sum_i\|v_i\|^2=285.
\]
No chromatic convention or imported SDP solver is needed for either inequality.

**Reproduction:** run `python scripts/check_pair_theta.py` with NumPy and SciPy installed (do not use Python's `-O` option, which disables assertions). To export the 408 exact coefficients, append `--witness pair_theta_witness.json`. The unmodified checker reproduces its solution deterministically from the incidence rules and minor indices. On success it prints the exact fraction above; feasible is not SAT.
