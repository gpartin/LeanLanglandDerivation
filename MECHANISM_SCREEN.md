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
| 2. Two-dimensional Dirac surface | Stage 9 proves the `k_z=0` plane wave is uniform across `z` and an isolated plane leaks. Stages 11–17 derive occupied rotating-layer equations and a numerical opposite-phase wall candidate with reduced axial confined levels. | Prove an infinite stable interface and a full two-dimensional Dirac mode, then a native prime operation on it. Open. |
| 3. Chi memory and delayed feedback | Stage 20 proves a native one-step chi face response `4h²x`. Stage 21 proves that two *spatial neighbor-transfer* legs return `36a` to a point source. These are exact Lean results, not a full two-time-step solution. | Include the time update, on-site forces and matter coupling; obtain a variable `p` correction from native prime-indexed configurations. Open. |
| 4. Coherent divisor clocks | Stage 19 proves prepared period-divisibility returns. Their decoded filters are idempotent and the prime-two filter fails the Hecke square. | An action-derived coherent operation richer than the prepared Boolean readout. The tested candidate fails. |
| 5. Wave multiplication with chi conversion | Stage 20 proves `Ψ_next(receiver,0) = -4h²xy/19` for explicit native inputs. Fourier characters multiply by adding momenta, but the prepared quarter-mode product moves level 40 to 64. | A repeatable, level-preserving, prime-indexed operation with chi feedback. Raw product fails. |
| 6. Face circulation and Dirac bits | Stage 8 counts projective directions: the simple planar `p=2` picture has three, while the full three-dimensional scalar-refinement picture has seven. The Dirac derivation supplies a free uniform-vacuum mode with mass set by chi. | Derive a physical two-dimensional state space and prime-indexed circulation operators, not a bit-count analogy. Open. |
| 7. Primitive closed paths / graph zeta | The separate CubicalZeta work has a graph return determinant and graph-zeta zeros. It is a finite graph identity; no action-derived transfer to the chosen elliptic curve or classical zeta is established. | Native path weights and a Frobenius/Hecke correspondence with curve point counts. Open. |
| 8. Periodic chi backgrounds | Stages 11–17 give one exact occupied homogeneous history and a finite-slab interface candidate. No periodic prime family is derived. | Solve the coupled native equations for a natural family, show its transfer maps preserve a common space and obey the prime recurrence. Open. |
| 9. Localized excitation family | The interface calculations probe concentration, but not stable localized particles or a prime-indexed family. | Existence, stability, native indexing and operator composition all remain open. |
| 10. Spectral curve dynamics | The exact prepared level-40 curve has a quartic and a companion elliptic curve; finite-field checks match 43 good primes through 199. Stage 7 finds the same Jacobian in an ordinary nearest-neighbor control, and Stage 18 rules out bare-covering symmetry of the selected level. | Native selection of the spectral level, a natural operator on its arithmetic states, and independent Hecke eigenvalues. Open. |

## Ranking and decision

**Strongest physical lead:** combine 3 and 5. The pinned action demonstrably
transports chi and generates a bilinear wave response. The next decisive test
is a full two-step chi/matter update on a finite-support launch, with its
return coefficient derived symbolically. A fixed return weight of 36 cannot
by itself equal `p` for an arbitrary prime. A prime-dependent state space or
configuration would need to emerge naturally.

**Strongest arithmetic result:** 10. The prepared C19 spectral curve has
genuine genus-one arithmetic, but its shared Jacobian with the nearest-neighbor
control shows that this fingerprint alone is not C19-specific. The level is
chosen in the analysis; no Hecke action follows from the curve equation.

**Best geometric hypothesis requiring prior work:** 2. A surface could make
the planar rank-two arithmetic relevant, but the current reduced numerical
wall spectrum is not a proof of the needed full surface theory.

**Explicit failed simple candidates:** the bare coverings (1), divisor-readout
filters (4), raw wave product (5), and direct Fourier refinement (within 6/10).
These failures are scoped to the stated preparations and operators.

No route currently meets the Hecke test. This screen does not establish a
Langlands correspondence from the action or a connection to the Riemann
zeta zeros. The most useful near-term result is to compute the full native
two-time-step response, then check whether any proposed prime-indexed
configuration changes the return coefficient while preserving transport.
