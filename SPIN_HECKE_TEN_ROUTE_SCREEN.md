# Spin routes and the native Hecke question

Source pins: this repository imports unchanged C19Core
`49a92eebe11889fa9c152906d7bf5aa3e10b93ff` through the shared Lean
environment. The separate cubical Dirac source inspected for this screen is
`LeanDiracDerivation` commit `76cd3496654f598c2e90181df35bd749c8364624`.
Its `standard_cubical_continuous_turn_inverse` proves that opposite spin
rotations undo one another; `cubical_continuous_turn_two_pi` and
`cubical_continuous_turn_four_pi` prove the sign flip and return. That
source is **not imported** into this repository's Stage 29.

## What spin supplies

[Stage 29](LeanLanglandDerivation/Stage29SpinRouteScreen.lean) proves for
arbitrary inverse linear routes `U,V` on an eight-component cubical space:

```text
UV = VU = I  ==>  (U+V)^2 = (U^2+V^2) + 2I.
```

The separate Dirac rotor supplies a concrete inverse pair on its free
cubical fiber. This is a real **two-return mechanism**, correcting the
earlier suggestion that spin cannot supply the prime-two term. The algebra
is shared by any inverse pair; the action has not selected `U+V` as a
prime-indexed operator on the lattice-derived arithmetic states. Taking
the native full `2π` turn literally gives `U=V=-I`, hence eigenvalue
`-2` for `U+V`. Stage 29 independently counts the small Jacobian model
over `F₂` and proves `a₂=-1`. Taking opposite unit lattice translations
on the prepared quarter wave gives `i+(-i)=0`. Neither literal choice
matches the target; choosing an angle to force `-1` would be a fit.

The general good-prime recurrence also needs `pI` for every prime `p`.
Two inverse spin routes explain the coefficient two at `p=2`, but do not
by themselves generate the prime-dependent route family.

## Ten candidate mechanisms screened

| Route | Tested result | Gate still open |
| --- | --- | --- |
| 1. Opposite spin rotations | The inverse-pair `+2I` identity is proved in Lean. Literal full turns give eigenvalue `-2`, while `a₂=-1`. | Derive a specific rotor sum and angle from the unchanged action and an arithmetic state space. |
| 2. Two internal Dirac copies | The separate `free_fermion_copy_exchange_involution` supplies an inverse exchange. Its bare sum with its inverse is `2X`, with possible eigenvalues `±2`, so it does not by itself yield `a₂=-1`. | Derive nontrivial copy-dependent paths on an occupied native sector. |
| 3. Oriented face circulation | The separate cubical incidence stage proves the directionwise Clifford square and the three-axis incidence square. Their fixed local return count does not furnish a prime-indexed family. | Couple the oriented faces to a derived family of `p` routes rather than label the fixed cube by primes. |
| 4. Chi-supported two-dimensional surface | Stage 8 proves rank-two projective direction count `p+1`, an appropriate source of prime-dependent branches. Stages 24–25 show the tested plane and wall fail to give the required invariant protected surface. | Find an action-supported surface and prove its spinor sector is invariant. |
| 5. Chi-mediated return loops | Stage 21 proves the weighted native two-bond return `36I` on a source displacement; Stage 22 retains the other native forces in the full time response. | Derive `p` distinct returns from a native prime-indexed construction, rather than rename a fixed weight. |
| 6. Periodic chi backgrounds | Stages 11–17 contain an occupied homogeneous history, but no solved family of prime-period backgrounds or common transfer space. | Solve a native periodic family and check composition and stability. This route has no operator to test yet. |
| 7. Spin-weighted planar covers | New Stage 29 proves that **no nonzero fixed complex weights** on the three bare index-two covers commute with exact C19 transport even on the physical level-40 torus. The exact three-point response matrix has determinant `-10240/3`. | State-dependent chi/spin dressing could alter the maps or weights; the fixed bare-cover family is excluded. |
| 8. Current and forward/reverse transport | Opposite native translations have the two-return algebra on a linear space, but Stage 28 proves single translations are additive, and the quarter-wave inverse pair has eigenvalue `0`, not `a₂=-1`. | Construct a current-based correspondence that respects the full coupled dynamics or a proved invariant linearized sector. |
| 9. Native bit multiplication | Stage 20 proves a bilinear chi/psi response; raw character multiplication sends the selected transport level from 40 to 64. | Find a dressed product that preserves a common spectral space and composes at arbitrary prime indices. |
| 10. Spectral-curve correspondences | The chosen C19 level gives genus-one arithmetic and the known Jacobian; Stage 7 finds the same Jacobian in an ordinary nearest-neighbor control. Classical modularity supplies external Hecke operators, not native ones. | Derive maps of that curve from independent action-level operations and compare their eigenvalues. |

The exact selected-level calculation is reproducible with
`python scripts/check_spin_route_screen.py`. Its three physical points
have cover commutator rows `(16,24,16)`, `(16,8,16)`, and
`(-40/3,320/27,0)`. Lean proves the general inverse-pair identity,
the fixed-weight obstruction on the physical level, and the point count
`#E(F₂)=4` giving `a₂=-1`. The script checks the response determinant
and literal candidate eigenvalues using exact fractions.

## Decision

The most promising **mechanism to test next** combines routes 1, 4 and 5:
derive an invariant chi-supported spinor sector, then construct opposite
spin-weighted routes through an action-supported rank-two covering family.
At `p=2`, test that the cross terms are the native `2I` return and that
the operator's eigenvalue is `-1`; at a second good prime, require its
`pI` return and the independently computed curve trace. A fixed phase
on the existing bare covers cannot do this. No route currently proves a
native Hecke operator, a Langlands correspondence from the action, or a
physical electron identification.

The subsequent [chi-supported gate](CHI_SUPPORTED_SPIN_GATE.md) makes the
two-prime test exact: Stage 30 counts `a₇=0` and proves that no single
inverse route indexed by powers can simultaneously give `a₂=-1` and
`a₇=0`, for **any** nonzero route eigenvalue. Stage 31 identifies the
native transverse chi/matter channels; finite-box rotating-core
calculations find localized linear modes but not an eight-component
Dirac embedding. The best surviving candidate must use genuinely
distinct prime-dependent paths on a proved common state space.

Stage 32 then proves a native parity symmetry of the complete nonlinear
update that fixes the prepared core and isolates the transverse chi/matter
response. This supplies an action-level reason for the candidate **large
component sector**; it still does not furnish the cubical Dirac readout
or the prime-dependent paths.
