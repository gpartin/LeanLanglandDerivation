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
the existing zero-matter Dirac theorem to that mode remain unproved.

Run `python -X utf8 scripts/check_counts.py` for exact finite-field and
eta-product checks through prime 199. This is evidence, not a theorem about
all primes. The pinned C19Core stencil and local Lean stage have compiled;
the public repository is available for review. See [AUDIT.md](AUDIT.md) for precise
status.
