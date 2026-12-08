# Propagating the Boolean condition from one middle layer

Let (p=2m+1) be an odd prime, although the energy identity only needs
(p) odd. Split (2p-2) points as (Osqcup F), with (|O|=p) and
(|F|=p-2). Assume real block weights (x(A)), (|A|=p-1), satisfying
(sum_{Asupset S}x(A)=1) for every (|S|=p-2). No sign assumption
is made. Let
[
 X_r(Q,J)=x(Qcup(Fsetminus J)),qquad |Q|=r, |J|=r-1.
]
Let (B^O_r) be the down-incidence matrix from (r)-sets to ((r-1))-sets
on (O), and define (B^F_r) on (F) similarly. The *finite shadow*
of layer (r) is (B^O_r X_r). For any matrix (W) put
(E(W)=sum_{ab} W_{ab}(W_{ab}-1)).

**Identity.** For (1le rle m),
[
 E(B^O_r X_r)=sum_{i=1}^{r-1}(p-2i)E(X_i).
]
**Consequence.** If the whole lift has integer weights, requiring
(X_m) and (B^O_m X_m) to be binary guarantees all weights are binary.
With cyclic symmetry, only the central layer needs the one-per-orbit
constraints, provided the whole real incidence lift exists. Existence of
an integer lift remains a separate condition. This is a reduction, not a
construction of a positive solution.

## Incidence and Johnson identities

The forward rows and their complement counterparts give, respectively,
[
 B^O_r X_r + X_{r-1} B^F_{r-1}=mathbf1,qquad
 X_r(B^F_{r-1})^{mathsf T}+(B^O_r)^{mathsf T}X_{r-1}=mathbf1.
]
The second equation indexes the row ((Osetminus Q)cup J) with
(|Q|=r, |J|=r-2), and takes complements of its extensions.
Complementation preserves weights: subtract (1/p), sum the zero row
conditions over all supersets of any proper subset, and apply
inclusion–exclusion to isolate the unique disjoint block. The sign is
((-1)^{p-1}=1).

Write (Z_r=X_r-mathbf1/p). Both incidence equations become homogeneous
since each row on the left has a total of (p) extensions before centring.
Multiplying the first on the left by ((B^O_r)^{mathsf T}), the second on
the right by (B^F_{r-1}), and subtracting gives
[
 (I+A_O)Z_r=Z_r A_F.
]
Here (A_O,A_F) are the usual one-point-swap adjacency matrices on
(r)-sets of (O) and ((r-1))-sets of (F).
This follows since the incidence Gram diagonals are (r) and (r-1)
and their only nonzero off-diagonals correspond to one swap.

The sum of (Z_r)'s entries is zero. This follows by induction from
the sum of the forward equations:
(rsum Z_r+(p-r)sum Z_{r-1}=0), starting with (sum Z_1=0).
It does not require the presence of a cyclic automorphism.

## Energy identity

From the homogeneous forward equation,
[
 |B^O_r Z_r|^2=|Z_{r-1} B^F_{r-1}|^2
                  quad	ext{(squared Frobenius norms)}.
]
On the ((r-2))-subsets of (F), the right Gram operator
(B^F_{r-1}(B^F_{r-1})^{mathsf T}) is ((p-r)I+A_F).
The Johnson identity at the previous layer changes its action on
(Z_{r-1}) into ((p-r+1)I+A_O) on the left. The other Gram
operator ((B^O_{r-1})^{mathsf T}B^O_{r-1}) is
((r-1)I+A_O). Subtracting gives
[
 |B^O_r Z_r|^2-|B^O_{r-1}Z_{r-1}|^2
       =(p-2r+2)|Z_{r-1}|^2.
]

For completeness, write
(a_i=inom p iinom{p-2}{i-1}),
(b_r=inom p{r-1}inom{p-2}{r-1}).
Then (E(X_i)=|Z_i|^2-a_i(p-1)/p^2), while
[
 E(B^O_r X_r)=|B^O_r Z_r|^2 -
     b_r(p-r+1)(r-1)/p^2.
]
The difference of the two consecutive shadow baselines, divided by
(a_{r-1}/p^2), is
((p-r)(p-r+1)-(r-1)(r-2)=(p-1)(p-2r+2)).
This converts the norm recurrence into the energy recurrence.
The shadow at (r=1) is the original single row through (F), of
weight 1, so its energy is zero. Telescoping proves the identity.

If (x) is integer, every (w(w-1)) is nonnegative, vanishing exactly
when (win{0,1}). For (r=m) every coefficient (p-2i) is positive.
A binary middle shadow therefore forces binary weights in all lower
layers. Use the assumed middle block condition and complementation for
the rest.

Finally, two real incidence-valid lifts with the same middle layer agree
everywhere. Apply the homogeneous norm recurrence to their difference;
the zero middle shadow and positive coefficients force all lower
difference layers to vanish. If the middle layer has sum one in each
translation orbit, the translation-summed lift and the constant-one
vector have the same incidence (equal to (p)) and the same middle
layer. This uniqueness forces every orbit sum to be 1.

At (p=17), the middle layer and its shadow contain 156,434,850 and
125,147,880 entries, respectively. There are 9,202,050 central
translation orbits. This is much smaller than the full problem but
still large. The separate integer-lift requirement should not be dropped.

## When a proposed middle layer has a real lift

The centered Johnson identity is sufficient as well as necessary for a
real incidence lift. This section gives the linear criterion; the lift's
integer and binary tests above are still required.

On an (n)-point subset lattice, let (H_j=ker B_j), and use normalized
iterated up-incidence maps to identify its image at each higher level.
The usual harmonic decomposition into these mutually orthogonal images
follows by iterating the adjoint down/up operators. Their commutator on
level (s) is ((n-2s)I): a remove-one/add-one walk and an
add-one/remove-one walk have the same swap terms, so only their diagonal
counts differ. Inductively the down-incidence factor from level (s)
to (s-1) on harmonic degree (j) is
(sqrt{(s-j)(n-s+1-j)}); it is zero at (s=j).
The one-swap eigenvalue is therefore
(	heta_j(n,s)=(s-j)(n-s-j)-j).
These eigenvalues decrease strictly over the harmonic degrees in the
levels considered here.

In the equation ((I+A_O)Z_m=Z_m A_F), the nonzero components must
match finite degree (j) with fixed degree (ell=j-1), because
[
  1+	heta_j(p,m)=	heta_{j-1}(p-2,m-1)quad(1le jle m),
]
and finite degree zero has no partner. To construct (Z_r), (rle m),
keep the middle components with (jle r), transport through the
normalized harmonic identifications, and multiply by ((-1)^{m-r}).
The down-incidence factors on both sides at a matched degree are the
same, since
[
 (r-j)(p-r+1-j)
   =((r-1)-(j-1))((p-2)-(r-1)+1-(j-1)).
]
These matching factors and the alternating sign give both homogeneous
incidence equations. At (r=1), degree one on the finite side has sum
zero, as needed through (F). Define the high layers by complement.

The only unused rows have (m) moving points. Complement the fixed
column index in these rows. The seam equation then says
[
 K_OZ_m+Z_mK_F=0,
]
where (K_O) connects disjoint (m)-sets on (O) and (K_F) connects
disjoint ((m-1))-sets on (F). On degree (j) in the (s)-set
layer of (2s+1) points, disjointness has eigenvalue
((-1)^j(s+1-j)): for a harmonic function on (j)-sets, count the
(s)-sets disjoint from a given set that contain each (j)-set,
then use inclusion–exclusion to move the sum from a complement back
to the given set. At (j=ell+1) the two seam eigenvalues cancel.
This proves every incidence equation, completing existence of the
unique real lift.

If the proposed middle matrix is rational, the lift can instead be
computed rationally, without square roots. The down row equation
(X_{r-1}B^F_{r-1}=mathbf1-B^O_rX_r) can be multiplied on the right
by an integer (H) with (B^F_{r-1}H=(r-1)!I), using the explicit
factorial inverse from [the signed transversal construction](https://github.com/userfypp/loose-ends/blob/research/erdos-0835-cyclic-rigidity/problems/erdos_0835/cyclic_signed_transversals.md).
Then divide each entry by ((r-1)!). This gives a finite exact
divisibility check for an integer lift. The Johnson equation alone
over the reals gives no such integrality promise.

In particular, at the original cyclic parameter, it is equivalent
to search for one middle-layer binary matrix satisfying all of:
its shadow is binary; its centered matrix satisfies the Johnson
identity; every downward factorial division is integral; and the
middle layer has exactly one selected block per translation orbit.
The lift is then automatically a genuine cyclic solution.

## Alternative mixed model: real nonnegativity in place of integrality

If the unique real lift is nonnegative, every entry is at most 1 by the
incidence equations. For a binary central block layer its finite shadow
is then automatically binary: it is an integer nonnegative sub-sum of
an incidence sum that equals 1. In the energy identity all the lower
terms are now nonpositive rather than nonnegative. It again follows
that each is zero, so the real lift is genuinely binary. Thus an exact
alternative uses binary choices in the middle layer and nonnegative
**continuous** lower weights (or their induced linear inequalities);
it need not also impose divisibility. This does not allow dropping
both integrality and nonnegativity.

See also [the one-step congruences](cyclic_middle_congruences.md),
[automatic integrality at the two smallest controls](cyclic_middle_small_integrality.md),
and the [exact checker](scripts/check_middle_slice.py).
