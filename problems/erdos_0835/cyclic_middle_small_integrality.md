# Automatic integrality in the eight- and twelve-point controls

These are small **exact** cases of the middle-slice reduction. They do not assert automatic integrality at \(k=16\). Assume a binary central matrix \(X_m\) satisfying the affine Johnson equation and the finite packing condition \(D_O X_m\in\{0,1\}\); let \(X\) be its unique real signed lift. Fixed-index packing follows as well: at a selected cell all its finite Johnson neighbors are zero, so the Johnson identity forces all its fixed-index neighbors to be zero.

For \(k=4\), \(m=2\) and the downward relation reads \(X_1(R,\varnothing)=1-(D_O X_2)(R,\{i\})\) for every fixed index \(i\). These numbers are binary. Complement determines the rest.

For \(k=6\), there are seven finite points and five fixed indices. Write \(b_x=X_1(\{x\},\varnothing)\) and \(a_{e,i}=X_2(e,\{i\})\) for a finite pair \(e\). Each central column, indexed by a fixed pair \(ij\), is a triple packing on the seven finite points. The column has five triples: \(\sum_x b_x=1\); summing \(b_x+\sum_{e\ni x}a_{e,i}=1\) gives \(\sum_e a_{e,i}=3\) for every \(i\); then summing the next incidence relation gives \(3\sum_R X_3(R,ij)=21-3-3=15\).

Let \(Y_{ij}\) be that column's six uncovered pairs on the seven points. The same relation gives
\[
  \mathbf1_{e\in Y_{ij}}=a_{e,i}+a_{e,j}\in\{0,1\}.
\]
At each finite point \(x\), this implies \(\deg_{Y_{ij}}(x)=2(1-b_x)\), independent of the fixed pair. The degree is even since the complementary pairs through \(x\) are covered two at a time by triples.

A six-edge simple graph with all degrees even cannot have a degree-six vertex: its other six vertices would each need degree at least two, exceeding total degree twelve. If it has a degree-four vertex \(u\), its four neighbors must have degree at least two, already exhausting the twelve. Its two zero-degree vertices \(v,w\) are the same in all ten graphs by the common degree sequence. In every column the only covered pairs through \(u\) are \(uv,uw\), so the central triple \(\{u,v,w\}\) must occur in every column. This contradicts fixed-index packing for any two adjacent columns. Hence all degrees are zero or two and \(b_x\in\{0,1\}\).

For a fixed finite pair \(e\), the five coordinates \(a_i=a_{e,i}\) have every pairwise sum in \(\{0,1\}\). Subtracting sums shows they all share a fractional part, which is 0 or 1/2. If they are integers, each is 0 or 1 and at most one is 1: a coordinate \(\ge2\) would force every other coordinate \(\le-1\), and one \(\le-1\) forces every other one \(\ge1\), both impossible. In the half-integer case each is \(1/2\), except possibly one \(-1/2\): a coordinate \(\ge3/2\) forces all others \(\le-1/2\), and one \(\le-3/2\) forces all others \(\ge3/2\). Two negative halves cannot coexist. Their contribution \(\sum_i a_i(a_i-1)\) is therefore zero in the integral case and \(-5/4\) or \(-1/4\) in the fractional case. The middle energy equation reads \(0=5E(X_1)+3E(X_2)\). We already have \(E(X_1)=0\), so no fractional row can occur. The lower layers are binary and complement handles the upper layers.

Thus at \(k=4,6\) neither additional integrality constraints nor continuous nonnegativity tests are needed for the real lift. This need not follow from the same argument for larger fixed-index layers.
