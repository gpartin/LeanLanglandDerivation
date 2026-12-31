# Chi-supported spin and two-prime gate

Source: unchanged C19Core action and weighted stencil pinned at
`49a92eebe11889fa9c152906d7bf5aa3e10b93ff`. The localized core is
the same prepared numerical profile as Stage 26: chi components `(c,0,r)`
and occupied matter `(0,p,0)`, with no refitting of action coefficients.
This is a test of proposed mechanisms, not a completed electron or
Langlands derivation.

## Exact results in Lean

[Stage 31](LeanLanglandDerivation/Stage31TransverseCoreChannels.lean)
specializes the native first-order wedge and area adjoints to transverse
inputs `delta chi=(0,u,0)` and `delta psi=(f,0,b)`. It proves

```text
delta(chi wedge psi) = (0, c*b-r*f, 0),
adj(chi, (0,m,0)) = (-conj(r)*m, 0, conj(c)*m),
adj((f,0,b), (g0,0,g2)) = (0, conj(f)*g0-conj(b)*g2, 0).
```

The other two required adjoint identities are formalized there too.
These formulas explain why the smallest chi-supported **component** block
contains chi channel 1 and matter channels 0 and 2. They are exact local
algebra from the pinned action. They do not prove an eight-component
cubical Dirac map or an infinite-lattice tangent spectral theorem.

[Stage 32](LeanLanglandDerivation/Stage32TransverseParity.lean) gives a
stronger exact structural result. Define the internal parity

```text
S chi = (chi0, -chi1, chi2),   S psi = (-psi0, psi1, -psi2).
```

Lean proves `next(h, S old, S now) = S next(h, old, now)` for **arbitrary
full fields**, including the weighted chi spring and area feedback. It
proves the prepared live core is fixed by `S`, the transverse inputs are
odd under `S`, and every odd field has precisely the transverse support
above. Positive and negative transverse preparations remain exact
parity partners after an update. Lean further proves their updated
background chi components and occupied matter component agree at
every site and any perturbation amplitude; the centered response has
only transverse components. Differentiating this exact symmetry
mathematically makes the odd tangent sector invariant; the derivative
step itself is not yet formalized in Lean. This sector has many spatial
degrees of freedom and is **not** a proved cubical spinor fiber.

[Stage 30](LeanLanglandDerivation/Stage30SpinPrimePowerTest.lean)
independently counts the small Jacobian over `F₇`: seven affine points
plus its point at infinity, giving `a₇=0`. Stage 29 proved `a₂=-1` from
the same model. Stage 30 then proves, for **every nonzero complex `z`**:

```text
z² + z⁻² = -1   and   z⁷ + z⁻⁷ = 0   are incompatible.
```

Thus no single spin/clock/Floquet route reused as `T_p=U^p+U^(-p)` can
match the traces at both good primes 2 and 7 on one common eigenmode.
Changing the proper-time calibration through chi only changes `z`; it
does not evade this algebraic no-go. This excludes the **single-route
power assignment**, not a family of genuinely different native
prime-indexed correspondences.

## Full rotating-core numerical controls

The full real-linear tangent is implemented independently from the
action-derived force in `scripts/check_live_core_tangent.py`. The
frequency-resolved chi dressing test is reproducible with

```text
python scripts/check_chi_dressed_sector.py --side 8
python scripts/check_chi_dressed_sector.py --side 12
```

For each bare transverse matter input, it solves
`(J_chichi + omega² I) delta chi = -J_chipsi delta psi`, with `omega²`
equal to the input's native Rayleigh stiffness (not a fitted constant).
The chi equation residual falls below `2e-9` on side 8, while the
remaining matter eigen-defect is about `15.97` or `20.75`. The four
dressed real launch axes generate Krylov ranks `4,8,12,16,20` through
depth four on both box sizes. This slaved dressing is not invariant.

The radial orbit tangent and complete two-layer rotating update are
reproducible with

```text
python scripts/check_radial_tangent_modes.py --side 8
python scripts/check_radial_tangent_modes.py --side 12
```

The radial basis has 420 and 1008 real current-layer dimensions.
Matrix symmetry defects are below `1.2e-13`; out-of-radial leakage is
below `1.5e-14`. The transverse chi-1 / matter-0,2 block has 210 and
504 real current-layer dimensions and zero measured tangent coupling
to the other components. These are finite periodic-box calculations,
not a Lean theorem of invariant infinite-volume dynamics.

Two force-tangent modes are strongly core-localized on each box:

| Side | Tangent eigenvalues | Core share | Maximum selected frame leakage |
| --- | --- | --- | --- |
| 8 | `-590.340`, `-669.153` | `>0.9987` | `0.00210` |
| 12 | `-590.427`, `-669.257` | `>0.9986` | `0.00212` |

The displayed frame leakage is the largest norm outside the four-real-
dimensional span of those two force eigenvalues and their phase partners.
Its persistence shows that this convenient small span is not invariant
under the full rotating update. Diagonalizing the **full transverse
two-layer update** instead finds several highly localized unit-modulus
Floquet eigenmodes: the first two positive angles are about `0.18176`
and `0.24989` on side 8 and `0.18173` and `0.24989` on side 12. This is
finite-box **linear** stability of those modes, not nonlinear particle
stability or a cubical spinor identification. Their pure-power candidate
values at prime 2 are approximately `1.8693` and `1.7554`, not `-1`;
Stage 30 rules out matching both primes by changing one angle anyway.

## Decision

We proved an exact chi-supported parity symmetry and found localized
linear modes, but not an action-level invariant eight-component Dirac
fiber or an intertwining cubical incidence map. Nor did we derive a
prime-indexed operator. The best remaining route needs genuinely
different `p`-dependent, chi-dressed paths on a proved common spinor
space. A single repeated spin/clock route and the fixed bare covers are
excluded. The next rigorous gate is to formalize the derivative consequence
of Stage 32 in Lean and derive (rather than choose) a map from its
localized odd modes to the cubical Dirac representation.

## Stage 33: direct occupied-core Dirac and parity-route checks

The separate free Dirac derivation at
`LeanDiracDerivation` commit `76cd3496654f598c2e90181df35bd749c8364624`
proves `cubical_phase_readout_intertwines` for **two identical uniform
continuum Klein–Gordon channels** with one common nonzero mass. Its
`cubicalPhaseReadout` uses their two positions and two velocities.
It does not supply an occupied-core map. Stage 33 tests the necessary
local channel structure against the unchanged pinned C19Core action.

For core `chi=(c,0,r)` and matter `psi=(0,p,0)`, a transverse matter
change `(f,0,b)` changes the middle area by `m=c*b-r*f`. The native
area adjoint sends it back as `(-conj(r)*m,0,conj(c)*m)`. Lean proves:

* The dark direction `(f,b)=(c,r)` has zero area variation and feedback.
* The bright direction `(f,b)=(-conj(r),conj(c))` has feedback equal to
  `(c*conj(c)+r*conj(r))` times that direction. If this native squared
  norm is nonzero, the bright response cannot vanish.

These are exact local identities, not the full tangent eigenvalues.
Other terms in the action can couple or offset them. The full nonradial
real-linear transverse force tangent is independently probed with
`python scripts/check_full_transverse_spectrum.py --side 8 --modes 6`
and the same command with `--side 12`. The two core-localized eigenvalues
are approximately `(-669.153327,-590.339932)` and
`(-669.257158,-590.427223)`, respectively. Each value appears twice
in the real spectrum. The eigenvectors are **not** ordinary complex
phase partners: multiplying one by `i` leaves an eigen-residual of
about `0.0176` or `6.457`, respectively. The doubling is therefore
**not** two equal complex KG channels.
Core shares exceed `0.99869`, and eigenpair residuals for these four
values are below `5e-12`. The script checks real matrix symmetry.
These are finite periodic-box force eigenvalues; the rotating two-layer
Floquet spectrum and spatial propagation need separate treatment.

Thus directly substituting these two distinct localized force eigenvalues
into the single-mass **free** readout would break its equal-channel
premise. This does not exclude a different dressed or variable-mass
Dirac map. No invariant occupied-core spinor fiber has been derived.

Lean also proves `parity_commutes_with_translation` and tests the
new native symmetry `parityDecoratedShift n = parity ∘ shift n`.
Two such operations compose to the ordinary shift by the **sum** of
their displacements, because parity squares to one. On an exact point
field, the labels 2 and 3 therefore fail the required coprime product
label 6. Chi-supported parity supplies an involution, but no independent
prime-indexed correspondence or weight-two Hecke rule. This exclusion
applies only to parity-decorated translations.

The strongest next gate is an explicit invariant, localized map from
the occupied odd tangent to a cubical Dirac phase space, including the
spatial incidence and proper-time readout. Only then can a truly native
prime-indexed operation be tested on that space; neither parity nor
translation provides one by itself.

## Stage 34: occupied complex-structure gate

The previous phase-pair wording was too strong. The full transverse
tangent is real-linear but fails complex linearity on actual occupied
core perturbations. The updated `check_full_transverse_spectrum.py`
reports `||J(i v)-i J(v)||` for point inputs in chi-1, matter-0 and
matter-2. On side 8 these are approximately `6.457`, `6.315`, and
`1.343`; on side 12 they agree to about `0.002`. The background
area-Laplacian components at the core are nonzero on both boxes.
The most localized force eigenvectors likewise fail the phase-partner
test despite their repeated real eigenvalues.

Lean identifies the exact source: the pinned native area adjoint
contains conjugated transverse matter amplitudes. For nonzero
background area `g`, its response to input `i` differs from `i` times
its response to input `1`. Lean proves that any nonzero **scalar** chi
clock rescaling preserves this mismatch. This is a local necessary
condition, not a theorem that the entire occupied tangent lacks every
possible emergent complex structure.

Lean constructs an *algebraic* doubled coordinate
`(f,b,conj(f),conj(b))`. The local chi area response is complex-linear
when written on the enlarged coordinate space and agrees exactly with
the native adjoint on the physical conjugate-paired subset. This is
Nambu-style bookkeeping, **not** an invariant occupied-core Dirac
spinor or an additional dynamical field. To finish the spinor map we
must account for the fact that the physical conjugate-paired subset is
not a complex vector subspace; Lean verifies this explicitly. We must
also prove that a finite, localized doubled subspace is closed under
the **full two-layer update**, and derive its spatial incidence and
chi-based time/distance readout. The measured frame leakage from the
earlier candidate remains an obstruction to that specific subspace.

For prime operations, Lean proves that conjugating bare translations
by *any* reversible field readout still preserves their additive
composition. Hence a mere change into chi-measured coordinates cannot
turn the bare translations at indices 2 and 3 into a coprime Hecke
product. A successful prime operation must alter the actual routes or
state space, rather than relabeling existing translations.
