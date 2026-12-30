# Calculator, Langlands, and zeta: a scoped bridge test

The on-disk computational-universe suite at
`C:\Papers\paper_experiments\computational_universe` reports Boolean gates,
an integrated full adder, a 16-case two-bit ADD test, and a limited processor
trace. These are prepared finite simulations using the installed `lfm`
simulator. Its older scalar-chi equations are **not** the pinned C19Core
two-vector action used by this repository. They show that engineered C19
substrates can encode bit operations under that simulator; they do not yet
transfer as a theorem about the current action.

The closer action-level source is
`C:\Papers\External\LeanCubicalZetaDerivation`. Its
`docs/WAVE_MULTIPLICATION_RESULTS.md` reports an exact first two native
steps in which a prepared chi displacement `x` and Psi displacement `y`
create an adjacent Psi signal `-4h²xy/19`. A second prepared chi
displacement `z` couples it into an `xyz` output. The later waveform test
is approximate and attenuated. `docs/ARITHMETIC_CHAIN_RESULTS.md` reports
that the multiplication/division chain still copies measured outputs
between separately prepared stages. This project pins C19FieldSectors
commit `04d1a573` and Lean 4.35.0-rc2, rather than importing the current
C19Core revision and shared Lean 4.36.0 environment. A direct cross-repo
action and dynamics bridge remains to be verified.

Its `CubicalZeta/PhaseDivisibility.lean` proves that an *ideal* prepared
clock of period `d` returns after `n` counts exactly when `d ∣ n`.
Hardware emulation tests finite precision separately. Stage 19 reconstructs
the exact phase-return test in this repository's pinned Lean environment.
Write `D_d f(n) = f(n)` if `d ∣ n`, and `0` otherwise. Lean proves:

```text
phase_d(n) = exp(-2πi n/d) = 1  iff  d divides n, for d > 0
D_m D_d f(n) = f(n) if both m and d divide n, and 0 otherwise
D_m D_d = D_(m*d)  when m and d are coprime
D_d² = D_d
```

The first three lines give useful arithmetic, including coprime
multiplicativity. The fourth gives a decisive control: these decoded clock
operators cannot be weight-two Hecke operators. At `p=2`, on the constant
signal and count `n=2`, `D_2²` returns `1`, while `D_4 + 2I` returns `2`.
Lean proves this concrete mismatch in
`divisor_readout_no_hecke_square`. This excludes **this operator family**;
it does not exclude a different native correspondence with the required
extra sublattice branches and weights. The ability to calculate a product
or test primes supplied by a program is distinct from the action selecting
prime-indexed spectral symmetries and their eigenvalues.
As a separate arithmetic check, `scripts/check_counts.py` computes
`a_2=-1` for the proposed 15a8 Jacobian. A plain return filter has only
`0` and `1` as eigenvalues, so it cannot represent that particular
eigenvalue on its own.

For Riemann/zeta, `LeanCubicalZetaDerivation` has an exact *finite graph*
inverse-return determinant. Its nontrivial root equation is
`1 + u² + 4u⁴ = 0`; in the chosen coordinate `u = 2^(-s)` those roots lie on
`Re(s)=1/2`. This is a graph-zeta result, not a result about the classical
Riemann zeta function. Its Lean `finite_delay_determinant_linear_count`
gives a linear zero-count bound for any fixed finite positive-delay
determinant, and `fixed_scale_limit_periodic` preserves a common imaginary
period in pointwise limits at fixed branching scale. Neither construction
has the required classical spectrum. Computing prime tests with prepared
clocks does not itself create the Euler product or identify its zeros.

The first pinned-action wave product and its spectral-level control are now
proved in `Stage20NativeWaveProduct.lean`; see the derivation ledger.

**Best next mathematical test:** derive, from the pinned action, one
state-space-preserving family of prime-indexed correspondences whose
composition contains the extra prime-square term. Check its action on the
native transport spectrum *before* comparing eigenvalues with the
15a8 newform. For a zeta claim, an independently action-derived
infinite-scale return law and its zero-count asymptotics are additional
requirements. The existing calculator and finite graph results do not
establish either bridge.

## Pinned-action wave product

With axial background `χ₂=19`, prepare `χ₀=x` and `Ψ₂=y` at one source
site. A face-neighbor receiver begins with no matter. With equal initial
Cauchy layers and step `h`, Lean now proves directly from the pinned
C19Core gradient and update:

```text
gradP(receiver, component 0) = 4xy/19
Psi_next(receiver, component 0) = -4h²xy/19.
```

The native face weight two and action variation supply the coefficient.
This closes the first multiplication handoff under the current action.
The older two-stage cascade and signal restoration have not been ported.

Lean also proves that pointwise products of exact lattice Fourier
characters add their momenta and that an `n`th character power is its
`n`th harmonic. This is Fourier algebra, not a proof of a physical
`n`-stage multiplier circuit. Two prepared planar quarter characters
produce torus coordinates `(-1,-1)` from `(i,i)`. The exact C19 transport
level changes from 40 to 64. Raw bilinear mode multiplication therefore
does not preserve that selected spectral level and cannot alone be its
Hecke operation. A coupled or projected native correspondence remains open.

The first chi feedback leg is now exact as well: the neighbor's chi
displacement becomes `4h²x` after one native step. The sum of squared
weights for one immediate reversal of a C19 bond is 36. These facts make
chi a credible feedback channel, but neither is a two-step return theorem
or a source of the variable prime coefficient required by Hecke.
