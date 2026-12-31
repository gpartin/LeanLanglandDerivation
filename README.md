# LeanLanglandDerivation

Investigation of arithmetic curves obtained from the unchanged C19 two-field
lattice action. The exact weighted 19-point stencil and Fourier symbol come
from C19Core. The algebraic curve is a *prepared spectral level*; this project
does not claim that native evolution selects that level or produces a Langlands
correspondence.

The first Lean stage proves the planar algebraic level equation on the nonzero
complex torus, its quarter-wave specialization, quartic factorization and
binary-quartic invariants, and the quadratic-in-`y` discriminant factor for
the full planar family. See [DERIVATION.md](DERIVATION.md) for equations and
[RED_TEAM.md](RED_TEAM.md) for gaps.

The second stage proves a modulo-eight obstruction to primitive projective
points. Standard local arithmetic then rules out a rational point on the
spectral curve, so it cannot be identified over `ℚ` with its proposed
Jacobian. Formalizing the general Jacobian theorem and the modular-form
identification remain open.

Stage 3 verifies an explicit quartic-to-elliptic covering formula and the
change to a small integral Weierstrass equation. Applying the established
binary-quartic Jacobian theorem identifies the companion curve
mathematically. The general geometric theorem itself is not formalized here;
the modular identification uses established external results. The small Jacobian model's
discriminant and finite bad-prime counts are recorded in the derivation.

Stages 4–7 give a nearest-neighbor control with the same Jacobian, a stronger
modulo-16 obstruction for the C19 quartic, distinct discriminant patterns for
the two planar spectral families, and a counterexample to literal Fourier
squaring as a level-preserving operator. The shared Jacobian is therefore not
specific to C19. No native Hecke action or Langlands mechanism has been proved.

Stage 8 tests the Dirac bit-counting lead against prime-indexed lattice
refinements. The planar and full three-dimensional direction counts differ;
the latter cannot realize the simple two-step scalar-return explanation
of the GL₂ Hecke correction. See the derivation for the exact scope.

Stage 9 proves the exact `k_z=0` reduction and that its waves are uniform
across the third direction, rather than localized on a two-dimensional
surface. A separate exact-stencil calculation shows a field isolated on
one plane couples to the adjacent layer. Stage 9 also tests prime-three
momentum refinement on a real C19 mode and
proves that this direct pullback fails to preserve level 40 or commute with
native transport. A summed prime-indexed correspondence remains open.

Stage 10 computes the exact quadratic psi response around an arbitrary
static chi texture from the current action, including its chi spring.
At fixed chi magnitude, orientation changes cannot lower the psi tangent
energy below its uniform mass floor. A self-consistent coupled interface
or magnitude dent would require a separate calculation.
The free 3D Dirac equation is already derived from the substrate-action
tangent in LeanDiracDerivation. This project tests the additional interface
conditions needed for a confined 2D mode; it does not rederive that theorem.

Stages 11–13 derive the native planar layer forces and prove an exact
homogeneous **occupied** rotating history: chi is 19/2, matter amplitude is
513/32, and every centered time step follows the pinned action. Its local chi
clock is 1/2. Lean also proves the exact rotating-layer force equations and
that any solution of their coupled spatial recurrence lifts to a native
time history. A finite-slab numerical search finds a bond-centered sign
change in chi with small residual and no zero-clock lattice site; run
`python scripts/search_rotating_interface.py`. This is a candidate only.
An infinite interface, a normalizable 2D Dirac mode, and the extension of
the existing zero-matter Dirac theorem to that mode remain unproved in Lean.

Stages 14–16 strengthen this control. Lean proves the occupied bulk is a
global minimum of the co-rotating on-site potential, and the opposite-phase
chi/matter sign step has less native bond energy than the same-phase step.
Lean derives the spatially varying phase response from the native matter
gradient and proves a negative phase curvature criterion for a same-phase
wall. The first numerical candidate meets that criterion. Run
`python scripts/check_interface_tangent.py` for both finite-slab candidates
and the reduced axial in-plane levels. The opposite-phase candidate has two
concentrated, separated axial levels in that test; this does not establish
an infinite interface, full stability, or a 2D Dirac cone. Stage 16 checks
the in-plane Fourier coefficients against the exact weighted stencil.
Stage 17 proves the wedge variation for all three complex components;
the axial numerical matrix is only one restriction of that full tangent.
The derivation document gives a paper-level variational existence argument
for an opposite-phase infinite interface; its compactness and positivity
steps still need formalization and independent review.

Stage 18 returns to the Langlands question. Lean tests the three natural
index-two planar lattice coverings as a prime-indexed transfer. Their
quarter-wave images have native transport levels 56, 64, and 56 instead
of 40, so any positive fixed-weight sum fails to commute with native
transport. Bare scalar refinement composes multiplicatively but lacks
the weight-two prime-square Hecke correction. The same covering failure
occurs for an ordinary nearest-neighbor stencil, so this is a scoped
obstruction to these candidates, not a C19-specific Langlands mechanism.

Stage 19 tests the arithmetic lead from the on-disk C19 calculator and
CubicalZeta divisor-clock work. Lean proves that an ideal clock returns at
integer count `n` exactly when its prepared period divides `n`. Decoded
return filters multiply for coprime periods, but each is idempotent and
the prime-two filter fails the weight-two Hecke square relation. This is
an exact control on a prepared readout, not a theorem that the pinned
action generates prime-indexed operators. See [CLOCK_BRIDGE.md](CLOCK_BRIDGE.md).

Stage 20 proves the first wave multiplication step directly from the pinned
C19Core infinite-lattice action gradient: prepared chi and matter inputs
`x` and `y` create the adjacent matter component `-4h²xy/19` after one
centered update. Pointwise products of exact Fourier characters add their
momenta; at the prepared planar quarter mode this raw product changes the
C19 transport level from 40 to 64. Lean also proves that an `n`th power
of a spatial character is its `n`th harmonic. This excludes uncorrected
character multiplication as
a level-preserving Hecke operation on that mode. The second multiplication
stage and any native prime-indexed operator remain open.

A chi feedback control now proves that the same prepared displacement reaches
the face neighbor with amplitude `4h²x` in chi after one native update.
The fixed C19 two-bond reversal weight sum is 36. This verifies an outward
chi leg and a geometric path count; it does not yet prove a complete
chi-mediated return or the variable prime correction in a Hecke rule.

Stage 21 formalizes that spatial path calculation as an operator identity:
`chi_neighbor_two_bond_return` gives `36a` for a point-source chi displacement.
It omits the time update and nonlinear matter response by design. The
[ten-route mechanism screen](MECHANISM_SCREEN.md) records which candidate
operators fail, which leads remain open, and the next discriminating test.

Stage 22 computes the **full second centered time update** for the prepared
chi/psi launch. Lean proves that the source chi response contains the spatial
return `144h⁴x` alongside the evolved on-site and matter/area force, with no
parameters added to the action. The explicit expanded formula and an
independent exact-rational check are in [DERIVATION.md](DERIVATION.md) and
`scripts/check_two_step_response.py`. This is a two-step response, not a
prime-indexed operator or a Hecke relation.

Stage 23 tests the spin-1/2 suggestion directly. The separate native Dirac
derivation proves the `2π` sign flip and `4π` return. Lean here proves that
repeated full turns collapse to even/odd behavior, fail the prime-two Hecke
square when assigned as `T_n`, and that adding arbitrary ± spin signs to
the three tested index-two covers still fails to preserve native transport.
See [SPIN_RETURN_TEST.md](SPIN_RETURN_TEST.md) for source commits and limits.

Stage 24 explicitly keeps the **two four-component Dirac copies** in the
single-plane transport control. Lean proves each nonzero component leaks
to the adjacent layer with response `-6u`. A new full-field finite-slab
calculation finds a persistent negative transverse-chi tangent direction
in the earlier occupied wall candidate. This is a co-rotating energy
test, not a time-instability or surface-Dirac theorem. See
[TWO_COPY_SURFACE_TEST.md](TWO_COPY_SURFACE_TEST.md).

Stage 25 gives a stronger background control. The opposite occupied
states are connected by a common native complex phase of chi and psi.
Lean proves their on-site energy is constant along that path and that
the normal-bond energy of a wide equal-step rotation can be made
arbitrarily small. The original sign step costs 2166; a 16-bond
rotation costs about 1272. The uniform occupied bulk has no negative
full-field tangent levels in the numerical control, but no localized
surface. See [PHASE_WALL_OBSTRUCTION.md](PHASE_WALL_OBSTRUCTION.md).

Stage 26 checks a localized rotating chi core instead of the wall. Lean
derives all three native wedge-response channels. A copied matter input
requires axial matter dressing; chi response alone cannot cancel its
middle wedge channel. A parallel matter dressing preserves the entire
C19 area field exactly, but still changes the native onsite force.
An independent finite-time replay evolves both fields on periodic boxes:
the added matter stays concentrated at the core for the tested duration,
while the wedge-neutral launch leaves its neutral channel on the first
update. This does not construct an occupied Dirac spinor map. See
[LIVE_CORE_SPIN_PROBE.md](LIVE_CORE_SPIN_PROBE.md).

Stage 27 proves that the full native two-field update commutes with the
rotating core's component frame for arbitrary fields and unit phases.
An independent analytic real-linear tangent check finds that the literal
transverse matter readout drives chi and spans more than 16 real
directions under repeated tangent action on two periodic boxes. This
does not exclude a different dressed Dirac sector. See the Stage 27
section of [LIVE_CORE_SPIN_PROBE.md](LIVE_CORE_SPIN_PROBE.md).

Stage 28 tests a genuine native symmetry as a possible arithmetic
operator. Lean proves arbitrary site translations commute with the full
nonlinear update, then proves that translations indexed by prime distance
fail the coprime composition and prime-square return rules of weight-two
Hecke operators. This rules out that specific candidate, not all possible
native correspondences. See [MECHANISM_SCREEN.md](MECHANISM_SCREEN.md).

Stage 29 revisits spin as a return mechanism. Lean proves that two inverse
linear routes generate the algebraic `+2I` correction, then proves that
no fixed complex spin weights on the three bare index-two covers commute
with native transport even on the physical selected level. It also
checks the small Jacobian's `a₂=-1`. See the
[ten-route screen](SPIN_HECKE_TEN_ROUTE_SCREEN.md) for the surviving
chi-dressed hypothesis and limits.

Stages 30–31 test that hypothesis against two good-prime traces and the
localized core. Lean proves that no single inverse route reused as
`T_p=U^p+U^(-p)` can match both `a₂=-1` and `a₇=0`, and proves the exact
transverse chi/matter channel algebra. Finite-box linearization finds
localized rotating-core modes, but no small invariant cubical spinor
sector or prime-indexed action. See [CHI_SUPPORTED_SPIN_GATE.md](CHI_SUPPORTED_SPIN_GATE.md).

Stage 32 proves an exact parity symmetry of the full nonlinear native
update that fixes the rotating-core orientation and makes its transverse
chi/matter perturbations the odd component sector. This explains their
linearized channel closure structurally, but does not identify that
large sector with a cubical Dirac spinor or a Hecke action.

Stage 33 identifies an exact bright/dark split in the occupied core's
native area response. Full transverse numerical spectra on sides 8 and
12 find two distinct strongly localized force eigenvalues, so the existing
uniform-vacuum free Dirac readout has not been transported to this core.
Decorating native translations with the exact chi parity still fails
coprime prime composition. See [CHI_SUPPORTED_SPIN_GATE.md](CHI_SUPPORTED_SPIN_GATE.md).

Stage 34 corrects the earlier interpretation of the repeated real
eigenvalues: the modes are not ordinary complex phase partners. Lean
proves a nonzero occupied area response is conjugate-linear, and that a
scalar chi clock rescaling cannot remove this local effect. An explicit
doubled coordinate linearizes that term algebraically, but a closed
occupied Dirac spinor space remains unproved. Conjugating bare
translations by any reversible readout still fails coprime Hecke
composition. The script and gate document give the exact tests.

Run `python -X utf8 scripts/check_counts.py` for exact finite-field and
eta-product checks through prime 199. This is evidence, not a theorem about
all primes. The pinned C19Core stencil and local Lean stage have compiled;
the public repository is available for review. See [AUDIT.md](AUDIT.md) for precise
status.
