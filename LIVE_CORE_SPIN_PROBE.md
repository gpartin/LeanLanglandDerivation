# Live chi core: second matter input control

This is a finite-time diagnostic of a proposed localized electron spin input,
not a derivation of an occupied Dirac spinor. The eight cubical Dirac fiber
coordinates are an internal free-sector readout; the present test changes one
native three-component matter field on a nonuniform, occupied core.

## Sources and preparation

The separate local `LeanMuonDerivation` checkout was at
`c6130102ad4aa19314812ea0788d842e3fe1b922` with uncommitted research
files when this test was first run. Its local research source is
`research/localized_chi_core.py` and `research/nonvanishing_spatial_rest.py`.
The former solves the exact standing matter, stationary axial chi, and
rotating transverse chi profile balances. The latter evaluates the unchanged
V3.7 action-derived weighted C19 force and synchronous centered update.
The source checkout records C19Core `0bf8f898a7d44ce08b3eb03e52262fed489e6a40`.
The exact periodic force and profile solver used for the numbers below
are included in [live_core_native.py](scripts/live_core_native.py), so
the numerical replay no longer depends on that checkout.
The Langland repository itself remains pinned to C19Core
`49a92eebe11889fa9c152906d7bf5aa3e10b93ff`; the force used here was
not independently recompiled against that newer pin. No action coefficient
or force was fitted in this test.

For each periodic box, prepare the solved unit-norm matter profile `p`
in matter component 1, with chi components `c` and `r` in components 0 and
2. The second input adds `epsilon*p` to matter component 0 on both native
time layers at the original matter phase rate. Evolve two histories with
the same full force: the original and the disturbed one. No chi value is
clamped after launch. Subtract the histories to read the added input.
The probe is *not* a defined embedding of either four-component free Dirac
copy on this background.

The exact native force rows already proved in the local
`LeanMuonDerivation/RotorPolarization.lean` give

```text
F(second input) - F(original input) = conj(c_i) L_C19(c p)_i / 361
```

when the same `p` is copied into the other transverse matter coordinate.
The row equality needed by that literal copy therefore requires the right
side to vanish at every site with nonzero rotating chi. This theorem is
about the force on the prepared background, not a general obstruction to
every possible dressed spinor.

## Replay

From this repository, with NumPy and SciPy installed:

```powershell
python -B scripts/check_live_core_copy.py --side 8 --steps 2400 --amplitude 1e-6 --mode copied
python -B scripts/check_live_core_copy.py --side 12 --steps 2400 --amplitude 1e-6 --mode copied
python -B scripts/check_live_core_copy.py --side 8 --steps 2400 --amplitude 1e-6 --mode parallel
python -B scripts/check_live_core_copy.py --side 12 --steps 2400 --amplitude 1e-6 --mode parallel
```

The same 8-cube-side run with amplitude `1e-4` agreed in displayed
normalized values to at least five significant figures. The profile
balance residuals were `5.27e-12` and `2.46e-12` for sides 8 and 12.

| Periodic side | Initial matter core share | Probe core share at step 2400 | Newly driven axial matter share | Chi/matter response norm | Probe/base phase winding ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| 8 | 0.999961984 | 0.999659791 | 0.001397486 | 0.123185418 | 0.942265744 |
| 12 | 0.999961185 | 0.999681829 | 0.001253376 | 0.118959522 | 0.942275927 |

The original profile's center share stayed constant to the shown digits.
The probe's matter norm at step 2400 was about `0.997` of its launch norm.
At launch, the copied-row force defect per unit probe norm was about
`76.675`, the axial matter force about `15.95`, and the chi force response
about `3.158`; the latter two quantify dressing omitted by a fixed-chi
test. The phase winding ratio is a diagnostic of this seeded mixture, not
an eigenfrequency or a physical mass ratio.

## Exact dressing calculation and second release

[Stage 26](LeanLanglandDerivation/Stage26LiveCoreDressing.lean) formalizes
the native wedge on the live orientation `chi=(c,0,r)`, `psi=(0,p,0)`.
For perturbations `dchi=(u,v,w)` and `dpsi=(f,a,b)`, Lean proves

```text
d(chi wedge psi) = (p*u+c*a, c*b-r*f, -p*w-r*a).
```

Consequently, a copied input `dpsi=(f,0,0)` drives middle-channel
`-r*f`, independent of `dchi`. Canceling that channel requires axial
matter `b` satisfying `c*b=r*f`. Lean proves the exact local
wedge-preserving candidate

```text
dchi=(-c*s, v, -r*s),   dpsi=(c*t, p*s, r*t).
```

For the `s=0` parallel candidate, Lean proves more: adding `t(x)*chi(x)`
to matter leaves the wedge and its entire weighted C19 difference
**exactly unchanged** at every site. Yet the complete native matter
gradient in components 0 and 2 changes by the onsite factor
`(|chi|²+|psi_new|²)` times the added component. Wedge cancellation
does not cancel the native local force or make a spinor eigenmode.

The script's `--mode parallel` sets the added matter parallel to the
local chi direction on **both** initial layers and releases the full
two-field update. At amplitude `1e-6`, the wedge change per unit probe
was below `1e-14` on both boxes, but the initial matter force defect
per unit probe was about `78.4` and chi force response about `3.23`.
On side 8 the wedge change per launch probe norm was already `0.0567`
after the first unrestricted update and `6.94` at step 2400. Thus the
wedge-neutral preparation does not remain wedge-neutral.

| Periodic side | Parallel probe core share at step 2400 | Axial matter share | Chi/matter response norm |
| --- | ---: | ---: | ---: |
| 8 | 0.996852644 | 0.050325957 | 0.206256299 |
| 12 | 0.996906971 | 0.049741211 | 0.132898383 |

Both tests remained mostly localized for this finite run, but the
parallel wedge kernel is **not** invariant under the complete update.
The numerical release is self-contained in this repository. The Stage 26
theorems compile against this repository's pinned C19Core.

## Conclusion and gate

The live chi core confines this additional input for the tested time and
box sizes, including the newly generated matter component. Thus the simple
statement that the second input must immediately disperse is false for
this preparation. The copied free-vacuum polarization is not an exact
same-frequency spin partner: it drives a new native matter component and
changes chi. These calculations do not establish long-time stability,
an electron identification, the cubical anti-commuting pattern on the
occupied core, or a Langlands operator.

Stage 27 now proves the full nonlinear update respects the two-phase
component frame, and the independent real-linear tangent calculation
below identifies the chi channels needed by a dressed input. The next
exact step is a native invariant sector with a justified map to the
cubical Dirac fiber and its two algebraic copies. No dimension for such
a dressed sector is assumed. The free-vacuum map cannot simply be copied
over.

## Full rotating-frame tangent

[Stage 27](LeanLanglandDerivation/Stage27RotatingCoreFrame.lean) proves for
arbitrary infinite-lattice fields and unit phases `a,b`:

```text
gradP(R(a,b) q) = R_psi(a,b) gradP(q)
gradC(R(a,b) q) = R_chi(a) gradC(q)
next(h, R(a,b) old, R(a,b) now) = R(a,b) next(h, old, now)
```

Here `R_chi` multiplies chi component 0 by `a`, and `R_psi` multiplies
matter components 0,1,2 by `ab,b,b`. The proof includes the exact
weighted C19 Laplacian, area feedback and chi spring, and imports the
unchanged action-derived gradients from pinned C19Core. It is a symmetry
theorem, not a stability or spinor theorem.

The [reproducible tangent script](scripts/check_live_core_tangent.py)
differentiates the complete force at the prepared localized rotating
core. Writing `J` for that **real-linear** derivative and `R` for the
one-step phase frame, the co-rotating first-order recurrence is

```text
R v[n+1] = (2 I + h² J) v[n] - R⁻¹ v[n-1].
```

For `A=L(chi×psi)/361`, `rho_c=|chi|²`, `rho_p=|psi|²`, and the native
chi well `m(rho_c)`, the script evaluates the tangent without fitting:

```text
delta A = L(delta chi × psi + chi × delta psi)/361
delta rho_c = 2 Re(conj(chi) · delta chi)
delta rho_p = 2 Re(conj(psi) · delta psi)
delta F_chi = -(delta rho_p + m'(rho_c) delta rho_c) chi
              -(rho_p + m(rho_c)) delta chi - L(delta chi)
              -conj(delta psi) × A - conj(psi) × delta A
delta F_psi = -(delta rho_c + delta rho_p) psi
              -(rho_c + rho_p) delta psi
              -delta A × conj(chi) - A × conj(delta chi)
```

`L` is the exact weighted 19-point stiffness, with face weight 2 and
edge weight 1. The chi well derivative is
`m'(rho_c)=15(rho_c-361)^4/19^8`.

This recurrence is an algebraic differentiation of the native centered
update; its full infinite-lattice Fréchet derivative is not yet a Lean
theorem. The script checks the analytic `J` against a centered finite
difference and checks the recurrence numerically. Run:

```powershell
python -B scripts/check_live_core_tangent.py --side 8
python -B scripts/check_live_core_tangent.py --side 12
```

The relative derivative errors are `7.53e-11` and `3.05e-10`; full-force
phase covariance errors are below `1.2e-16`. The literal transverse
matter launch produces nonzero chi tangent norms `3.158` and `0.672`
for its two polarization channels (side 8). The smallest matter-only
readout therefore fails its first invariance test in these finite boxes.
The real Krylov ranks generated by its four current-layer axes under
`J` are `4,8,12,16,20` through depth four on both sides 8 and 12 with
threshold `1e-9`. This numerical control rules out a 16-real-dimensional
`J`-invariant sector containing **those exact launch axes** at those
box sizes; it does not rule out different dressed launch axes or a
larger native sector. The two cubical Dirac copies are algebraic sectors
in the separate free derivation; no action-level occupied-core map to
them has yet been constructed. Long-time stability and a native Hecke
mechanism remain open.
