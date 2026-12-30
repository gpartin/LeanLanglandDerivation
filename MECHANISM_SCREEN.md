# Native arithmetic mechanism screen

Pinned source: C19Core `49a92eebe11889fa9c152906d7bf5aa3e10b93ff` through
C19Workspace. The action and weighted stencil are unchanged. This is a screen
of proposed routes, not a proof that every possible implementation of a route
fails. A candidate passes only if the action supplies its state space and
prime labels, its operators respect evolution, and they satisfy the weight-two
Hecke composition law with independently derived eigenvalues.

For distinct primes the target is `T_p T_q = T_{pq}`; at a good prime it is
`T_p T_{p^k} = T_{p^{k+1}} + p T_{p^{k-1}}`. The coefficient `p` must arise
from the construction, not be assigned to a return path afterward.

| Route | Concrete test and result | Missing bridge |
| --- | --- | --- |
| 1. Chi-guided coverings | Stage 18 proves all three bare index-two planar covers move the quarter mode off level 40. The same failure occurs for nearest-neighbor transport. | Derive a chi-dependent cover that commutes with the full coupled dynamics and composes at every prime. Open. |
| 2. Two-dimensional Dirac surface | Stage 24 proves both copies leak from an isolated plane and finds negative full-field tangent curvature at the prepared wall. Stage 25 proves the two occupied endpoints are connected by a phase path with arbitrarily small normal-bond energy. | Find a different action-supported localized background, then derive both surface Dirac copies and prime operations. Open; this wall cannot supply protected positive tension. |
| 3. Chi memory and delayed feedback | Stages 20–21 prove the first chi face response and spatial two-bond return. Stage 22 proves the full two-step prepared source response, isolating `144h⁴x` and retaining the evolved chi/psi force. | Obtain a natural prime-indexed operation whose return varies as `p` and respects the coupled evolution. Open. |
| 4. Coherent divisor clocks | Stage 19 proves prepared period-divisibility returns. Their decoded filters are idempotent and the prime-two filter fails the Hecke square. | An action-derived coherent operation richer than the prepared Boolean readout. The tested candidate fails. |
| 5. Wave multiplication with chi conversion | Stage 20 proves `Ψ_next(receiver,0) = -4h²xy/19` for explicit native inputs. Fourier characters multiply by adding momenta, but the prepared quarter-mode product moves level 40 to 64. | A repeatable, level-preserving, prime-indexed operation with chi feedback. Raw product fails. |
| 6. Face circulation and Dirac bits | Stage 8 counts planar versus full-rank directions. Stage 23 proves that **single repeated turns** and signed bare covers fail. Stage 29 proves that a **sum of inverse spin routes** has the exact algebraic `+2I` return, which Stage 23 did not test. Stage 30 proves a single fixed inverse route reused as `T_p=U^p+U^(-p)` cannot match both `a₂=-1` and `a₇=0`, whatever its angle. | Derive an invariant chi-supported spinor sector and a genuinely prime-dependent family of routes from the action. |
| 7. Primitive closed paths / graph zeta | The separate CubicalZeta work has a graph return determinant and graph-zeta zeros. It is a finite graph identity; no action-derived transfer to the chosen elliptic curve or classical zeta is established. | Native path weights and a Frobenius/Hecke correspondence with curve point counts. Open. |
| 8. Periodic chi backgrounds | Stages 11–17 give one exact occupied homogeneous history and a finite-slab interface candidate. No periodic prime family is derived. | Solve the coupled native equations for a natural family, show its transfer maps preserve a common space and obey the prime recurrence. Open. |
| 9. Localized excitation family | The interface calculations probe concentration, but not stable localized particles or a prime-indexed family. | Existence, stability, native indexing and operator composition all remain open. |
| 10. Spectral curve dynamics | The exact prepared level-40 curve has a quartic and a companion elliptic curve; finite-field checks match 43 good primes through 199. Stage 7 finds the same Jacobian in an ordinary nearest-neighbor control, and Stage 18 rules out bare-covering symmetry of the selected level. | Native selection of the spectral level, a natural operator on its arithmetic states, and independent Hecke eigenvalues. Open. |
| 11. Native lattice translations | Stage 28 proves site translation commutes with the **complete nonlinear** chi/psi update. Its operators compose by addition of displacement. For the natural single-axis distance indexing, the prime-2 and prime-3 product differs from index 6 on a point field; at prime 2 the square lacks the required `+2 I` term. | A nontrivial correspondence or state space beyond single-site translations. Prime labels and the return coefficient cannot be supplied by translation distance alone. Open. |

## Ranking and decision

**Strongest physical lead:** combine 3 and 5. The pinned action demonstrably
transports chi and generates a bilinear wave response. Stage 22 now proves
the full two-step prepared source response: the spatial return contributes
`144h⁴x`, while evolved local chi and matter/area forces also contribute.
A fixed return weight of 36 cannot by itself equal `p` for an arbitrary
prime. A prime-dependent state space or operation would need to emerge
naturally.

**Strongest arithmetic result:** 10. The prepared C19 spectral curve has
genuine genus-one arithmetic, but its shared Jacobian with the nearest-neighbor
control shows that this fingerprint alone is not C19-specific. The level is
chosen in the analysis; no Hecke action follows from the curve equation.

**Geometric hypothesis requiring a different background:** 2. A surface
could make planar rank-two arithmetic relevant, but the prepared occupied
wall has negative localized full-tangent curvature. The restricted axial
levels cannot establish a stable surface Dirac branch.

**Explicit failed simple candidates:** the bare coverings (1), divisor-readout
filters (4), raw wave product (5), direct Fourier refinement (within 6/10),
and single-axis translations indexed by distance (11).

Stage 32 proves the prepared live core is fixed by an exact native
parity symmetry and that its transverse chi/matter response is the
odd component sector. This closes the **component-support** concern
for that core, but neither selects a four-component cubical spinor
subspace nor constructs prime-indexed operators.

Stage 29 strengthens the bare-cover result: **even arbitrary fixed complex
spin weights** on its three index-two branches fail to commute with native
transport on the prepared physical level. Its separate inverse-pair theorem
shows why spin is nevertheless a live lead when the routes themselves are
derived and dressed. See [the ten-route screen](SPIN_HECKE_TEN_ROUTE_SCREEN.md).
These failures are scoped to the stated preparations and operators.

Stage 28 is the strongest exact dynamics-symmetry test so far: unlike bare
coverings, translation really commutes with the action-derived nonlinear
update, yet its additive group law has no native weight-two Hecke correction.
This does **not** exclude sums of translations, chi-dependent operations,
or correspondences on a separately justified arithmetic state space.

No route currently meets the Hecke test. This screen does not establish a
Langlands correspondence from the action or a connection to the Riemann
zeta zeros. The two-step response is now calculated. The remaining bridge is
an action-derived prime-indexed operation that preserves transport and
satisfies Hecke composition without labels assigned after the calculation.
