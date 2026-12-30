# Does the native spin-1/2 return supply the Hecke return?

## Sources and the tested assignment

The action and stencil remain pinned to C19Core
`49a92eebe11889fa9c152906d7bf5aa3e10b93ff` through C19Workspace.
The separate LeanDiracDerivation checkout was read at
`76cd3496654f598c2e90181df35bd749c8364624`. Its
`LeanDirac/LorentzSpin.lean` proves
`native_cubical_spin_scale_eq_half`,
`cubical_continuous_turn_two_pi`, and
`cubical_continuous_turn_four_pi` for the oriented-cube spinor: a full
`2π` turn negates every component, and `4π` restores it. Its
`SubstrateActionFreeDirac.lean` supplies the existing uniform-vacuum
action-to-free-Dirac certificate with chi setting the mass scale.

Stage 23 tests the *additional proposal* that repeated full turns can be
used as prime-indexed operators. The turn law is represented on each
cubical component by `R_n z = (-1)^n z`. The Dirac theorem is not imported
into this repository; this is a formally verified consequence of its
stated endpoint law, not a new proof of the Dirac bridge or an identification
of spin rotations with Hecke operators.

Lean proves `spin_turn_even`, `spin_turn_odd`, and
`spin_turn_seven_equals_eleven`. All odd turn counts give the same minus
sign. In contrast, the separately reproduced point-count data for the
prepared curve have `a_7=0` and `a_11=-4` (numerical evidence from
`scripts/check_counts.py`, not a general Lean modularity theorem). Thus
the bare spin sign cannot distinguish these prime fingerprints. More
decisively, `spin_turn_assignment_fails_hecke_square_two` checks that the
direct assignment `T_n=R_n` misses `T_2 T_2=T_4+2I` on a nonzero cubical
component.

Stage 23 also tests whether spin signs can fix the three natural planar
index-two covering transfers. Stage 18 already derived the exact transport
commutator `16a+24b+16c` at the prepared quarter mode. For every choice
`a,b,c∈{+1,-1}`, Lean proves it is nonzero in
`spin_signed_three_covers_not_transport_symmetry`. This excludes only the
independently signed version of those three bare covers.

## Geometric and physical limit

The existing `k_z=0` sector is uniform through the third direction, and
an isolated plane leaks under the exact stencil (Stage 9). The occupied
chi-wall candidate has reduced axial bound levels, but no proved full
two-dimensional Dirac mode (Stages 11–17). Stage 22 proves chi/matter
feedback for a prepared two-step launch, but no derived map sends its
evolving fields to a prime-indexed operation on the Dirac spinor.

**Result:** spin 1/2 is real in the external native Dirac derivation, but
its two-valued rotation return is not the variable-prime Hecke return.
This is a scoped rejection of repeated-turn and signed-bare-cover
assignments, not a no-go theorem for all spinor/chi correspondences.
The next meaningful bridge would be an action-derived stable surface
spinor space together with its *specific* chi-mediated transfers; those
transfers must commute with native evolution before testing Hecke relations.
