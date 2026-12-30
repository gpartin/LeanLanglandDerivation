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
