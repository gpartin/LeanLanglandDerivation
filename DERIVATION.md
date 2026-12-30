# Exact stencil to arithmetic curve

C19Core pin: `49a92eebe11889fa9c152906d7bf5aa3e10b93ff`; Lean 4.36.0;
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` through C19Workspace.
The six face offsets have weight 2 and the twelve edge offsets have weight 1.
The exact native transport symbol is the weighted sum of squared differences
of lattice characters. Pairing opposite offsets and using cosine addition
gives

`λ = 48 − 8(cx+cy+cz) − 8(cx cy+cx cz+cy cz)`.

On `kz=0`, this is `40 − 16(cx+cy) − 8 cx cy`. The deliberately prepared
`kx=ky=π/2` mode has `cx=cy=0`, hence `λ=40` and `19²+λ=401`.
The exact sum-to-cosine identity is proved from the finite 18-offset
C19Core symbol in `native_symbol_cartesian`. This proof follows the already
published `LeanLorentz.transport_cartesian` pattern at commit
`cac88cf1bc98873871b50d9416b58c112087788f`; it is reused mathematics,
not an independently discovered correspondence.

For nonzero complex `x,y`, put `cx=(x+x⁻¹)/2`, `cy=(y+y⁻¹)/2`.
Algebraic rearrangement gives the level family

`(x²+4x+1)(y²+4y+1)=(36−λ/2)xy`.

At `λ=40`, the right coefficient is 16. This equation is valid on the
complex torus; its physical momenta lie on the unit-circle real locus. The
closure in `P¹×P¹` adds points and is not itself a new physical state.

As a quadratic in `y`, the level-40 equation has discriminant
`4(3x⁴−8x³−10x²−8x+3)`. The quartic factors as
`(x²−4x+1)(3x²+4x+3)`. Direct invariant arithmetic gives `I=16`,
`J=−20608`, and `4I³−J²=−424673280 ≠ 0`. The proposed short
Weierstrass equation is `Y²=X³−432X+556416`; its verified `j` candidate
is `−1/15`. The rational map from the affine spectral equation to the
quartic and its inverse away from the stated denominator are now Lean
theorems. Smooth compactification and identification of the **Jacobian**
remain open.

For the family put `t=36−λ/2`. Its quadratic-in-`y` discriminant factors as
`(−tx+2x²+8x+2)(−tx+6x²+24x+6)`.
Independent symbolic calculation of its discriminant in `x` yields
`256 t⁴(t−36)(t−12)²(t−4)`. Thus `λ=0,48,64,72` are candidate
exceptional levels. Lean proves the invariant-discriminant factorization
below; full projective fiber classification is still open here.

The expanded family quartic has coefficients `(12,96−8t,
t²−32t+216,96−8t,12)`. Its binary-quartic invariants are
`I=t⁴−64t³+1264t²−9216t+20736` and
`J=−2(t²−32t+144)(t⁴−64t³+1240t²−9216t+20736)`.
Lean proves these polynomial identities. The corresponding
`4I³−J²=6912 t⁴(t−36)(t−12)²(t−4)` is now proved in Lean as
`c19_family_invariant_discriminant`. Full geometric classification of the
exceptional fibers remains outside Lean here.

As a control, a face-only stencil with the same face weights has symbol
`4((1−cx)+(1−cy)+(1−cz))`, bounded above by 24 on real momenta; it cannot
reach the native `λ=40` level. This fixed-normalization comparison does not
show that genus-one dispersion curves are unique to C19. Comparable levels
and alternative stencils still require investigation.

## Local obstruction to identifying the curve with its Jacobian

The bihomogeneous closure in `P¹×P¹` is
`(X²+4XZ+Z²)(Y²+4YW+W²)=16XYZW`.
Each projective coordinate pair over `ℚ₂` can be scaled to integral
coordinates with at least one odd entry. Its quadratic factor modulo eight
is then one of `1`, `5`, or `6`. None of their pairwise products is zero
modulo eight; the right side is zero. Lean checks the finite residue statement
in `no_primitive_projective_solution_mod8`. The step from `ℚ₂` coordinates
to primitive residues is explained here but not yet formalized in Lean.

Thus the projective curve has no `ℚ₂` point and no `ℚ` point. It cannot be
isomorphic over `ℚ` to its Jacobian, which has a rational identity point.
The candidate Jacobian equation may still be correct: a genus-one torsor can
have the same good-prime point counts as its Jacobian without a rational point.

## The companion curve

For the lattice-derived quartic `v²=f(x)`, the verified invariants are
`I=16`, `J=−20608`, with `4I³−J²=−424673280 ≠ 0`.
The [binary-quartic Jacobian theorem](https://intlpress.com/site/pub/files/_fulltext/journals/cjm/2016/0004/0001/CJM-2016-0004-0001-a001.pdf#page=37)
then assigns the smooth projective quartic curve a genus-one structure and
the Jacobian

`E: Y²=X³−27IX−27J = X³−432X+556416`.

This applies even though the curve has no rational point. Its smooth
projective model is birational to the spectral curve by the Lean-verified
affine maps; uniqueness of the smooth projective model is classical algebraic
geometry. These general geometric theorems are **applied**, not proved in
our Lean library. The particular invariant values and nonzero discriminant
are checked locally.

As an independent concrete check, Stage 3 defines the quartic Hessian
`H=16(27x⁴+56x³−26x²+56x+27)` and sextic covariant
`G=2048(x²−1)(x⁴+x³+6x²+x+1)`. Lean proves the covariant identity
`H³−768Hf²+1318912f³=27G²`. It also verifies that, for `v≠0`,

`X=3H/(4v²),  Y=27G/(8v³)`

satisfy `E` whenever `v²=f(x)`. The [classical covering-map theorem](https://ntrg.math.unideb.hu/Cremona2024Talk.pdf#page=49)
identifies its projective extension as a degree-four map, the usual
2-covering. The local Lean statement proves the affine point equation,
not degree, extension across `v=0`, or an isomorphism of curves.

Lean also verifies the invertible change of affine Weierstrass coordinates
`X=144u+60`, `Y=864(2w+u+1)` between `E` and
`w²+uw+w=u³+u²`. This identifies two equations for the **Jacobian**;
it does not identify the spectral curve with either one.

Because the spectral curve fails locally at 2, it is not a locally soluble
member of the Tate–Shafarevich group. Good-prime count agreement alone
cannot establish local solubility or the bad-prime Euler factors.

## Point counts and local factors

At a prime where the spectral curve and its Jacobian have smooth proper
reduction, the reduced genus-one curve is a torsor under its Jacobian.
[Lang's theorem over finite fields](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=171)
gives that torsor a finite-field point. Choosing it identifies the two
curves over that finite field, so their **projective** point counts agree
at every such prime. This is a general theorem applied to this example;
the Lean library does not formalize Lang's theorem or the smooth models.
The exact script independently checks 43 primes from 7 through 199 and
includes the quartic's two possible points at infinity.

For the small integral Jacobian model, the Weierstrass quantities are
`b₂=5`, `b₄=b₆=b₈=1`, `c₄=1`, and minimal discriminant `Δ=−15`.
Lean verifies `c₄`, `Δ`, and `j=−1/15` from the displayed formulas.
The standard discriminant criterion then gives good reduction away from
3 and 5 and multiplicative reduction at 3 and 5. Exact enumeration on the
small model gives `a₂=−1`, `a₃=−1`, `a₅=1`, matching the eta series.
The local factors of the **Jacobian** are therefore
`(1+3⁻ˢ)⁻¹` and `(1−5⁻ˢ)⁻¹` at 3 and 5, respectively.
These local-reduction deductions are classical arithmetic, not Lean
theorems here. The spectral curve's particular quartic model also has
bad behavior at 2; do not equate the reduction of that model with the
Jacobian's good reduction at 2.

The small equation is [LMFDB 15.a7 / Cremona 15a8](https://www.lmfdb.org/EllipticCurve/Q/15/a/7),
whose established weight-2 newform is [15.2.a.a](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/15/2/a/a/),
the eta product `η(τ)η(3τ)η(5τ)η(15τ)`. Together with classical
elliptic-curve modularity, the binary-quartic Jacobian theorem, and Lang's
finite-field theorem, this gives the mathematical all-good-prime
identification. These inputs are external mathematics, not Lean proofs or
structures derived from the action. The
[nearest-neighbor Mahler-measure paper](https://arxiv.org/abs/1102.1153)
independently connects its Laurent polynomial with the conductor-15 curve.

## Nearest-neighbor specificity control

The ordinary square nearest-neighbor symbol is
`λ=8−2(u+u⁻¹+v+v⁻¹)`. At the prepared momentum `(π/2,2π/3)`
it equals 10. The level equation is `1+u+u⁻¹+v+v⁻¹=0`.
Multiplication by `uv` on the nonzero torus gives
`P(u,v)=u²v+uv²+u+v+uv=0`. Set `X=−uv`, `Y=(X−1)u`.
Lean proves the exact identity

`Y²+XY−X(X−1)² = u(uv+1)P(u,v)`.

Consequently `Y²+XY=X(X−1)²`; with `x=X−1`, `y=Y` this is
`y²+xy+y=x³+x²`. On `X≠0,1` and `Y≠0`, Lean verifies the inverse
`u=Y/(X−1)`, `v=−X(X−1)/Y` and its Laurent equation. This is a
birational correspondence on explicit opens. The elliptic curve has a
rational boundary point `(X,Y)=(0,0)`, unlike the selected C19 curve,
which has no `ℚ₂` point. They are different curves over `ℚ` despite
the classical identification of the same Jacobian.

For the nearest-neighbor family `P_c=u²v+uv²+u+v−cuv`, where
`c=(8−λ)/2`, the quartic factors as
`(u²−(c+2)u+1)(u²−(c−2)u+1)`.
Lean proves `I=c⁴−16c²+16`,
`J=−2(c²−8)(c⁴−16c²−8)`, and
`4I³−J²=6912c²(c−4)(c+4)`. C19's corresponding factor pattern is
`t⁴(t−36)(t−12)²(t−4)`. At the selected C19 level `t=16`,
the quadratic-in-`y` discriminant is four times the original quartic;
its invariants are 256 and 4096 times the nearest-neighbor selected
quartic's invariants. These scale to the same Jacobian. The C19
**algebraic** level `λ=46` also contains rational `(x,y)=(2,−1)`;
this point is outside the physical unit torus. Thus the no-point
obstruction at level 40 is not forced by the stencil alone.

## Quartic local check

For `q(x,z)=3x⁴−8x³z−10x²z²−8xz³+3z⁴`, modulus eight alone
admits the primitive square solution `(x,z,v)=(1,1,2)`.
Modulo 16 every primitive `(x,z)` gives `q` in `{3,11,12}`;
squares lie in `{0,1,4,9}`. Stage 5 proves both finite residue
statements and the signed-coefficient reduction modulo 16. Primitive
scaling of hypothetical `ℚ₂` coordinates rules out a local point on
this quartic as well. That local-field scaling remains mathematical
reasoning, not a Lean theorem.

## Native operator test

Literal Fourier-character squaring takes `(i,i)` from level 40 to
`(-1,-1)` on level 64. Stage 6 proves this is not a level-40
endomorphism. It excludes one obvious rescaling proposal, not all
correspondences. No independent prime-indexed operators or Hecke
relations have been derived from the unchanged action.

## Dirac bit incidence and prime-refinement control

The separate LeanDiracDerivation source at
`6658231bc769bf31956f6f0f41c3eba37e3aa76e` proves
`cubical_kahler_dirac_square`: its oriented three-bit incidence operator
satisfies `D²=3I`. Same-axis two-step crossings return; opposite routes
around a face cancel by their signs. Those eight labels are **internal
oriented cells**, not eight physical C19 sites. This result is cited here,
not imported as a Lean dependency or shown to act on the spectral curve.

Stage 8 tests prime-indexed lattice counts using Mathlib's projective-space
cardinality theorem. Modulo a prime `p`, rank two has
`#P¹(F_p)=p+1` directions and rank three has
`#P²(F_p)=p²+p+1`. The fixed Dirac three-bit count coincides with
`p+1` only at `p=2`. Scalar quotient residues number `p²` in rank two
and `p³` in rank three. Two index-`p` refinement steps have total index
`p²`, so they cannot end at the rank-three scalar refinement `pL`.

In the classical rank-two lattice Hecke construction, `p+1`
intermediate index-`p` sublattices lie on a two-step path to `pL`;
one copy already occurs in the index-`p²` operator, leaving `p`.
That path-count interpretation and the projective-direction-to-sublattice
bijection are **not formalized here**. The planar slice is selected by the
analysis; the Dirac signs have not been shown to produce positive Hecke
path multiplicities; and the native action has not selected prime-indexed
refinements or a common space on which their operators act.

## Planar reduction and the prime-three refinement test

Stage 9 proves directly from the pinned C19 stencil that setting `k_z=0`
gives the exact planar transport symbol

`λ(k_x,k_y,0) = 40 - 16(cos k_x + cos k_y) - 8 cos k_x cos k_y`.

The associated lattice character has identical phase at sites with the
same `x,y` coordinates, regardless of `z`. Thus the selected plane is a
sector of waves **uniform through the third direction**. This does not
derive a boundary field, a surface localization mechanism or a holographic
dual. A boundary theory would need its own action-derived invariant space
and a justified map to the bulk observables.
An independent test places a unit field on `z=0` and zero field elsewhere.
The exact weighted C19 neighbor difference at `(0,0,1)` is `−6`, so that
particular plane-supported state immediately couples to the bulk. This is
a transport-stencil calculation, not a theorem excluding every possible
surface mode of the nonlinear two-field equations.

The physically allowed cosine pair `(1/2, -2/5)` lies exactly at level
`λ=40`. Tripling both planar momenta uses the standard identity
`cos(3k)=4 cos³(k)-3 cos(k)` and gives `λ=40+1056/125`.
Lean proves that real momenta with these cosines exist and verifies both
levels using the full native symbol. On the Fourier-side cosine-field
space, Stage 9 also defines the exact transport multiplier and the direct
triple-momentum pullback. A constant-field witness shows these operators
do not commute. Consequently this natural prime-three rescaling is not a
symmetry of the selected spectral curve or of the native linear transport.

This is a test of **one** candidate. A classical Hecke operator sums over
all index-`p` sublattices and includes normalization; it is not simply
the map `k ↦ pk`. The planar direction count and this counterexample
neither construct nor exclude a more subtle native correspondence.

## Surface Dirac interface: action-level quadratic test

Stage 10 imports the **current** pinned `C19Core.Action`. For any static
`χ` texture and a perturbation `ψ=εu`, it proves the exact potential
expansion on a finite weighted lattice:

`V(χ,εu) = V(χ,0) + ε² Qχ(u) + ε⁴/4 Σ_i |u_i|⁴`, with

`Qχ(u) = 1/2 Σ_i |χ_i|² |u_i|²
       + 1/(2·19²) Σ_b w_b |χ_source∧u_source − χ_target∧u_target|²`.

The second line is nonnegative when the native bond weights are positive.
At fixed `|χ_i|²=19²`, Lean proves
`Qχ(u) ≥ (19²/2) Σ_i |u_i|²`. A rotation of `χ` at constant magnitude
therefore leaves the on-site mass-squared coefficient unchanged and cannot
make the *quadratic ψ energy* dip below the uniform mass floor. The signed
mass wall used in the textbook continuum surface-Dirac construction is
not supplied by this native fixed-magnitude texture.

The existing LeanDiracDerivation theorem
`LeanDirac.substrate_action_mode_to_free_dirac` at shared-workspace revision
`9b54f451301d18e31cd03aba5b3ec68f23e60e01` derives the scoped free
Dirac equation from the substrate-action tangent at a uniform vacuum.
Its Core pin is `08d4e14fc0b26857a08f631224cb58794a5abeae`; the
`C19Core/Action.lean` source blob there is identical to the blob at this
project's Core pin `49a92eebe11889fa9c152906d7bf5aa3e10b93ff`.
We use that **proved** 3D Dirac result as the starting point for the
surface question, while Stage 10 independently expands the current action
at nonuniform fixed χ. The Dirac theorem's uniform-background hypotheses
cannot simply be dropped.

The proved **uniform-vacuum continuum** Dirac Hamiltonian is
`H₃=αₓpₓ+αᵧpᵧ+α_zp_z+βm`. At `p_z=0`, its two
four-spinor coordinate blocks `(0,3)` and `(1,2)` carry respectively
`H₊=[[m,pₓ−ipᵧ],[pₓ+ipᵧ,−m]]` and
`H₋=[[m,pₓ+ipᵧ],[pₓ−ipᵧ,−m]]`. That is a valid algebraic 2D Dirac
reduction but is uniform through `z`. A localized continuum mass-wall
solution would use a normal profile and both blocks; no such signed
position-dependent `m(z)` is derived from the current C19 action.

The current action has a **χ spring** in `V(χ,0)`; the older quartic Dirac
reference action did not. Hence an arbitrary zero-ψ orientation texture
is not a zero-cost vacuum of the current action. Stage 10 retains the
spring in the baseline rather than silently using that older result.

This bound is for the ψ tangent with χ held fixed. It does not exclude
surface modes coupled to χ fluctuations, a nonuniform-magnitude χ dent,
or an embedded mode above the bulk mass floor. The existing four-component
Dirac theorem is a continuum/tangent result at a uniform vacuum; deriving
its factorization and the inhabitant's χ-calibrated time and distance for
a nonuniform interface remains open. A candidate interface must first
satisfy the current coupled field equations and then support a normalizable
third-direction profile whose in-plane evolution closes.
An arbitrary fixed texture need not satisfy those equations, so the
quadratic expansion alone is not a physical interface solution.
# Occupied planar interface from the pinned native action

Let the normal lattice coordinate be (z\in\mathbb Z), write the axial
chi component as (r_z\in\mathbb R), and let the transverse matter component
be (u_z i^n). These are an ansatz, not a claim that an electron has been
constructed. Define (Dq_z=2q_z-q_{z+1}-q_{z-1}). The exact weighted C19
Laplacian of a planar profile is (6D), because six units of native weight
reach each adjacent layer.

From the pinned action's gradients, the rotating-layer forces are

\[
F_{\psi,z}=\bigl((r_z^2+u_z^2)u_z+\frac{12}{361}r_zD(ru)_z\bigr)i^n,
\]
\[
F_{\chi,z}=\left(u_z^2+\frac{3(r_z^2-361)^5}{19^8}\right)r_z
+\frac{12}{361}u_zD(ru)_z+12Dr_z.
\]

The action-supported homogeneous occupied solution has
\(r=19/2\), \(u=513/32\). Its chi force is zero and its matter force is
\(\omega^2\psi\), with \(\omega^2=355585/1024\). The exact centered
step \(h=\sqrt{2048/355585}\) advances the phase by multiplication by
\(i\). Lean proves this at every site and time step, not just as a
continuum approximation. The existing chi clock reads \(1/2\).

For a possible interface with that bulk frequency, the necessary and
sufficient *within this planar rotating ansatz* spatial equations are
\(F_{\psi,z}=\omega^2 u_z i^n\) and \(F_{\chi,z}=0\) for all \(z\).
`rotating_profile_freely_evolves` proves that any exact profile satisfying
those equations is a native time history. It does **not** prove that a
nonconstant infinite profile exists. The local chi clock for such a profile
is \(|r_z|/19\).

The optional finite-slab search imposes odd chi and even matter symmetry
about a bond, \(r_0=-r_1\), \(u_0=u_1\), with far boundary
\((r,u)=(19/2,513/32)\). It finds a candidate with
\(r_1\approx9.03447588\), \(u_1\approx16.13448404\), and residual
about \(5.1\times10^{-12}\) on 24 and 48 positive layers. These
floating-point results are leads, not an infinite-lattice existence or
stability proof. The sign change occurs across a bond, so the sampled chi
clock need not vanish.

At nonzero matter amplitude, the action's on-site symmetric second
differences for amplitude and phase fluctuations differ by
\(2a^2\epsilon^2\). `occupied_quadratures_split` proves this exactly.
Thus the already-proved uniform zero-matter free Dirac tangent in
LeanDiracDerivation cannot be directly reused for this occupied interface.
The missing step is an exact coupled linearization about a proved interface,
followed by a normalizable transverse eigenmode and its in-plane Dirac
dynamics with chi-calibrated time and distance.

## Occupied well, phase control, and alternate interface

The exact rotating-profile equations are the Euler equations for the
co-rotating one-dimensional functional with on-site term
\[
U_\omega(r,u)=\frac{(r^2-361)^6}{4\,19^8}
+\frac{r^2u^2}{2}+\frac{u^4}{4}-\frac{\omega^2u^2}{2},
\qquad \omega^2=\frac{355585}{1024},
\]
and normal-bond term
\(6(r_{z+1}-r_z)^2+(6/361)(r_{z+1}u_{z+1}-r_zu_z)^2\).
This auxiliary functional encodes the rotating ansatz; it is not the
conserved native Hamiltonian.

Lean proves that \(U_\omega\) has a global floor at
\((r,u)=(19/2,513/32)\), with the same value under opposite signs. After
minimizing the quartic in \(u\), the exact difference from this floor for
\(s=r^2\le\omega^2\) factors as
\[
\frac{(4s-361)^2Q(s)}{278258696863744},\quad
Q(s)=256s^4-508288s^3+406601520s^2-163343298832s
+28073829706773.
\]
For \(s\le\omega^2<361\), writing \(t=361-s\ge0\) gives
\(Q=256t^4+138624t^3+56298672t^2+20323820592t
+2530550893109>0\). For \(s\ge\omega^2\), the on-site energy is
nonnegative, above the negative occupied floor. The bulk therefore has
an on-site double well in the chi sign **within the real axial slice**.
The full complex occupied vacua are connected by a common phase path,
as Stage 25 shows below. The exact opposite-phase sign
step has bond cost 2166; keeping the same matter phase adds
\(6(513/32)^2\) in wedge-area cost.

For a spatially varying imaginary matter perturbation
\(\psi_z=u_z+i\epsilon v_z\), Lean derives the **exact native-force**
identity
\[
\operatorname{Im}(F_{\psi,z}-\omega^2\psi_z)
=\epsilon L_{\rm phase}v_z+\epsilon^3v_z^3,
\quad L_{\rm phase}v_z=(r_z^2+u_z^2-\omega^2)v_z
+\frac{12}{361}r_zD(rv)_z.
\]
It proves that \(L_{\rm phase}u=0\) whenever the background satisfies
the exact recurrence. This global phase vector does not decay at infinity
for the occupied bulk, so it is not a confined mode. A two-site test with
\(r_0=-a,r_1=a,u_0=u_1=b\) has phase curvature
\(2(a^2+b^2-\omega^2+(12/361)a^2)\). Lean proves it is negative if
\(a,b>0\) and \(r_2u_2<2ab\). The finite-slab same-phase root meets
this inequality; its phase block has a localized negative eigenvalue
near \(-3.5644\). This is a negative direction of the restricted
co-rotating response, not a proof of real-time exponential growth in
the full two-field system.

A better numerical lead lets matter change sign with chi across the
central bond. On 40 positive layers, it gives
\(r_1\approx9.182737\), \(u_1\approx16.216974\), with maximum
force residual about \(2.5\times10^{-12}\). Its restricted phase block
has no negative eigenvalue in this finite test. The axial amplitude/chi
block has two interface-concentrated levels near 352.8657 and 358.4752
at zero in-plane momentum; at \(k_x=0.1\) they move to about 352.8876
and 358.4881. They are separated and shift smoothly near zero in this
test. A massive Dirac mode can also have a quadratic small-momentum
energy shift; these data alone neither prove nor refute that structure.
No first-order Clifford relation or spinor readout is established. The matrix
covers only axial chi and complex matter components. It omits the other
native vector components and cannot certify full stability or a spinor
mode.

The in-plane coefficients used in that reduced calculation come from
the exact 18-neighbor weighted sum:
\(A=24-4(\cos k_x+\cos k_y)-4\cos k_x\cos k_y\) and
\(B=2+2\cos k_x+2\cos k_y\), with normal operator
\(Af_z-B(f_{z+1}+f_{z-1})\). Lean verifies these finite sums and
\(A-2B=\lambda_{\rm planar}/2\). The factor of two distinguishes the
action Laplacian from the squared-difference transport symbol.

There is a paper-level direct-method existence argument for an
opposite-phase interface. Minimize the infinite sum of the nonnegative
on-site excess \(U_\omega-U_{\min}\) and the normal-bond energy among
profiles odd about the central bond, with \(r_z,u_z\ge0\) for \(z\ge1\).
The sign-step competitor has finite excess 2166. A minimizing sequence
with energy at most 2167 has each site's pair in a common compact
sublevel, because \(U_\omega\) is coercive. Diagonal subsequence
selection gives pointwise convergence; the energy, a supremum of finite
nonnegative sums, is lower semicontinuous and attains its infimum.
The factorization above shows that the positive quadrant's only
on-site minimum is \((19/2,513/32)\). Finite excess therefore forces
this far-field limit on the positive half-line, and oddness gives the
negative limit on the other half-line.

The minimizer has strict positive fields on the positive half-line.
If some \(r_j=0\), choose a zero with \(r_{j+1}>0\), possible because
the tail approaches the positive vacuum. The one-sided derivative of
the energy when raising \(r_j\) is negative: the chi spring contributes
\(-12(r_{j-1}+r_{j+1})\) for \(j>1\), with the central-bond version
also negative; the area term is nonpositive since \(u,q=ru\ge0\).
This contradicts minimality. With all \(r_j>0\), the same argument
at a zero \(u_j\) adjacent to positive \(u_{j+1}\) uses the negative
area derivative \(-(12/361)r_j(q_{j-1}+q_{j+1})\). Thus the sign
constraints are inactive. Finite-support variations give both native
layer recurrences, including the central layer by odd symmetry.
Stage 13 then lifts this profile to an exact native rotating history,
and its chi clock is nonzero at every site.

This argument uses standard compactness and lower-semicontinuity facts;
its infinite-volume steps, the strict-positivity argument, and the
profile's construction are **not yet formalized in Lean**. They should
be reviewed before treating interface existence as a verified project
theorem. The rigorous full 12-real-component tangent, a normalizable 2D spinor
branch, and the chi-based observer calibration remain open even if
that existence argument is accepted.

The direct-method discussion minimizes **inside the axial, real, odd
profile class**. It does not establish a minimum under all native complex
chi/psi perturbations. The later full-component finite-slab test below
finds a negative transverse-chi direction for this candidate, so the
restricted minimizer must not be called a stable physical surface.

The first full-component step is formalized in Stage 17. At an axial
occupied site \(\chi=(0,0,r)\), \(\psi=(u,0,0)\), the exact first wedge
variation for arbitrary complex vector perturbations is
\[
\delta(\chi\wedge\psi)=
(-u\,\delta\chi_1,\;-u\,\delta\chi_2-r\,\delta\psi_0,
\;-r\,\delta\psi_1).
\]
The full expansion also contains \(\epsilon^2\delta\chi\wedge\delta\psi\).
For a nonuniform interface, the second bond variation therefore includes
both the square of the first wedge variation and a pairing of the
*existing* background area difference with this second-order wedge.
Lean proves the exact wedge expansion and scalar norm-square identity.
The complete native 12-real-component operator and its spectral modes
have not yet been assembled or proved.

## Native index-two covering operator test

Stage 18 tests the first prime rather than assigning modular
coefficients to a candidate after the fact. The three planar determinant-two
covering matrices are
\[
A_0=\begin{pmatrix}1&0\\0&2\end{pmatrix},\qquad
A_1=\begin{pmatrix}1&0\\1&2\end{pmatrix},\qquad
A_\infty=\begin{pmatrix}2&0\\0&1\end{pmatrix}.
\]
Their images satisfy, respectively, the parity conditions “second
coordinate even,” “coordinate sum even,” and “first coordinate even.”
Lean verifies their determinants and that the matrices differ. Acting
on Fourier torus coordinates gives the unfitted transfer
\[
T_2f(x,y)=f(x,y^2)+f(xy,y^2)+f(x^2,y).
\]
For the action-derived transport multiplier \(M_\lambda f=\lambda f\),
the prepared mode \((x,y)=(i,i)\) has level 40. Its three covering images
have levels **56, 64, 56**. Lean proves the exact commutator on the
constant test function:
\[
(T_{2;a,b,c}M_\lambda-M_\lambda T_{2;a,b,c})1(i,i)
=16a+24b+16c.
\]
Thus unweighted transfer and every fixed positive-weight version fail
to commute with native transport on this mode. A single prime-two
counterexample is enough to reject this proposed all-prime operator
family on the full torus-function space. It does **not** rule out a
different state space, dynamically derived signed transfer, or another
prime-indexed construction.

The bare scalar pullback \(R_n f(x,y)=f(x^n,y^n)\) does satisfy
\(R_mR_n=R_{mn}\), but Lean proves it cannot satisfy the weight-two
relation \(R_p^2=R_{p^2}+pI\) for any positive \(p\): apply both sides
to the constant function. The same index-two covering test on ordinary
square nearest-neighbor transport gives commutator
\(4a+8b+4c\). Failure of unweighted covering transfer to preserve a
nonconstant dispersion level is therefore generic, not a special
arithmetic fingerprint of the C19 action. These tests narrow the search;
they do not construct Hecke eigenvalues or establish Langlands emergence.

## Pinned native product and spectral control

Stage 20 prepares one source with axial background `χ₂=19`, transverse
displacement `χ₀=x`, and matter displacement `Ψ₂=y`. The face-neighbor
receiver initially has no matter. The action-derived C19 gradient and
centered update give the exact first signal

\[
\operatorname{gradP}_{0}(\text{receiver})=\frac{4xy}{19},\qquad
\Psi_{0}^{\text{next}}(\text{receiver})=-\frac{4h^2xy}{19}.
\]

The sign and coefficient follow from the wedge, native face weight two,
and negative-gradient update. Lean checks the explicit initial field and
its one-step output. This is the first handoff of an analog multiplier.

Pointwise multiplication of exact spatial characters adds momenta; an
`n`th power produces the `n`th harmonic. This Fourier identity does not
establish a reusable native `n`-stage circuit. At
the selected planar quarter mode the coordinates square from `(i,i)`
to `(-1,-1)`. The exact C19 transport symbol takes values 40 and 64,
respectively. A raw product is not level preserving on this mode. A
Hecke candidate needs an independently derived correspondence that acts
on the same spectral state space and has the prime-indexed composition
law; none is proved here.

## Chi feedback control

For the same explicit launch, the pinned chi gradient and first update
at the face-neighbor receiver are

\[
\operatorname{gradC}_{0}(\text{receiver})=-4x,\qquad
\chi_{0}^{\text{next}}(\text{receiver})=4h^2x.
\]

Thus chi physically carries the first leg of a possible feedback path.
Lean also sums the weights squared over native reverse-bond choices:
six faces of weight two and twelve edges of weight one give 36. This
is a fixed geometric path weight. The sum does not assert that all these
paths make a full dynamical return, or that an action-selected
prime-indexed operation has the `pI` term of the weight-two Hecke law.

Stage 21 defines the native stencil's neighbor-transfer part
`(Nf)(s)=Σ_d w_d f(s+d)` and a point source `f=aδ₀`. It proves
`(N²f)(0)=aΣ_d w_d w_{-d}=36a`. This calculation isolates the spatial
out-and-back path. The full field update also contains on-site terms, the
centered time recurrence, and coupling to matter. The formula therefore
cannot be read as the complete chi-mediated two-step response. Its fixed
coefficient does not supply the variable `p` in a Hecke prime-square relation.

## Complete two-step prepared chi response

Stage 22 starts with equal old/current Cauchy layers carrying a point-source
transverse chi displacement `x`, a point-source matter component `y`, and
axial chi background 19. All amplitudes are real. The update is exactly
`q₁=next h q₀ q₀`, `q₂=next h q₀ q₁`, using the pinned action gradients.
At the source after step one, write `A=χ₁,0`, `B=χ₁,2`, `C=Ψ₁,0`,
`D=Ψ₁,2`. Direct expansion gives

```
A = x - h²(48x + (409/361)xy² + 3x¹¹/19⁸)
B = 19 - h²(19y² + 3x¹⁰/19⁷)
C = (48/19)h²xy
D = y - h²y(361 + y² + (409/361)x²).
```

The first evolved chi and area fields at the 18 neighbors obey
`Σ w_d χ₁,0(d)=72h²x` and `Σ w_d W₁,1(d)=72h²xy`.
Since `Σw_d=24`, the source area Laplacian is
`G=24(AD-BC)-72h²xy`. The complete second source chi component is

```
χ₂,0 = (2-48h²)A - x + 144h⁴x - h²F,
F = [C²+D²+3(A²+B²-361)⁵/19⁸]A + (2/361)DG.
```

`144h⁴x` comes from the 36 weighted reverse-bond paths and the factor
two in the chi spring gradient. `F` contains the evolved on-site regulator,
matter density and area coupling. The initial matter `y` affects both `A`
and `F`; it is not legitimate to identify the isolated return term with the
whole response. Lean's `second_chi_source_response` proves the exact
two-step identity with `F` represented by `chiLocalForce q₁ source`.
`scripts/check_two_step_response.py` independently expands that force and
checks the displayed closed form using exact rational arithmetic.

There is no prime label or `pI` Hecke correction in this launch. The local
amplitudes and time step are prepared values. Changing them can change the
total chi response, but cannot by itself establish a family of operators
obeying Hecke composition.

## Two-copy surface and full wall tangent control

The separate Dirac classification proves that the eight-corner fiber is
the direct sum of a minus and a plus four-component copy, both carrying
the same free uniform-vacuum Hamiltonian. Stage 24 keeps both copies in
an exact isolated-plane transport test. Each component with amplitude
`u` on `z=0` produces `-6u` at `z=1` under the native C19 Laplacian.
This does not test a chi-supported spread-out wall mode.

For the previously prepared occupied wall, Stage 24 also proves that a
transverse chi perturbation in component zero makes no first-order
wedge variation about axial `χ=(0,0,r)`, `Ψ=(u,0,0)`. The full-field
finite-slab script evaluates all three complex components of each field.
The decoupled transverse chi block at zero in-plane momentum is

```
K_jj = u_j² + 3(r_j²-361)⁵/19⁸ + 24,
K_j,j±1 = -12.
```

This follows from the matter density and regulator coefficient in the
pinned `gradC`, plus twice the normal C19 spring. On the numerical
opposite-phase profile, its lowest level is about `-15.52802815` at
48, 64 and 80 layers. A Gaussian trial vector gives Rayleigh quotient
about `-8.070793` at 80 layers. The full numerical Hessian agrees
with this analytic block to better than `6e-10` and with the older
restricted blocks to about `2e-7`. See `TWO_COPY_SURFACE_TEST.md`.

This is a negative direction of the finite co-rotating energy tangent.
It does not alone establish time-domain instability, nor identify any
of these tangent channels with the two Dirac copies. The wall-to-spinor
map has only been derived in the separate free uniform-vacuum setting.

## Common-phase escape from the occupied sign wall

At the two endpoints, both occupied fields change sign. The path
`χ(θ)=exp(iθ)(19/2)e₂`, `Ψ(θ)=exp(iθ)(513/32)e₀`,
`0≤θ≤π`, stays within the native complex field space. Lean proves
both densities and the co-rotating on-site potential are constant,
and `θ=π` reaches the opposite endpoint. The wedge rotates with
phase `exp(2iθ)`.

For two adjacent phases `z,w`, the reduced normal-bond cost is

```
6(19/2)² |w-z|² + (6/361)((19/2)(513/32))² |w²-z²|².
```

On `n` equal steps `z_j=exp(iπj/n)`, each bond has the same cost.
Stage 25 verifies the exact sum and the upper bound

```
E_n ≤ [6(19/2)² + (24/361)((19/2)(513/32))²] π²/n.
```

Therefore the cost can be arbitrarily small with the endpoints fixed,
while the single sign step costs 2166. The earlier direct-method
argument may still produce a minimizer in the **restricted real axial
class**, but it does not produce a positive-tension global minimizer
in the full native complex field class. A time-stabilized or metastable
texture is not excluded by this comparison. The occupied uniform bulk
passes a full finite-slab tangent control with no negative eigenvalues
within numerical precision, but it has no localized surface.
