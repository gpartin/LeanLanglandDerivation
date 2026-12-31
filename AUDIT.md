# Theorem and assumption audit

`Stage1Spectrum.lean` imports the action-derived stencil symbol from
`C19Core.Extensions.Stencil`. Its own proved statements are algebraic:
`native_symbol_cartesian`, `planar_symbol`, `prepared_quarter_wave`, `torus_level_iff`,
`quartic_factor`, `y_discriminant`, `binary_quartic_I`,
`binary_quartic_J`, `quartic_discriminant_numerator`,
`fiber_discriminant_factor`, `fiber_discriminant_coefficients`,
`family_quartic_I`, `family_quartic_J`, and
`exceptional_parameter_factor`.
The exact affine-to-quartic map and inverse where its denominator is nonzero
are `affine_to_quartic` and `quartic_to_affine`.
`Stage2LocalObstruction.lean` proves the finite residue theorem
`no_primitive_projective_solution_mod8`. The deduction from `ℚ₂` points to
primitive residues is currently mathematical reasoning in DERIVATION.md,
not a Lean theorem.
`Stage3JacobianCover.lean` proves the specialized Hessian–sextic syzygy,
the affine covering map's target equation, and the explicit Weierstrass
coordinate equivalence. These declarations likewise depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

The small-model `c₄`, discriminant and short-model `j` are checked by
integer/rational arithmetic. Local reduction type, Lang's theorem and
the full newform identification are not formalized in this project.

The statement that a nonsingular binary quartic has a smooth genus-one
compactification with Jacobian `Y²=X³−27IX−27J` is imported from classical
invariant theory, cited in DERIVATION.md. The project does not encode it as
a custom Lean axiom or pretend its proof is in this library.

No `sorry` or custom axiom appears in the source. A source archive of the
exact C19Workspace pin `49a92eebe11889fa9c152906d7bf5aa3e10b93ff`
was built locally through the shared Mathlib package cache: 7,545 Lake jobs
completed, including `C19Core.Extensions.Stencil`. The current stage then
compiled against that pinned build with `-DwarningAsError=true`. Its printed
audits for the native symbol, torus equivalence, quartic factor, family
factor and exceptional-parameter factor contained only `propext`,
`Classical.choice`, and `Quot.sound`.

This local build used path overrides because the shell could not resolve
`github.com`. The committed portable `lake-manifest.json` and `lakefile.toml`
pin the same C19Core revision by Git for CI. The cached C19Core checkout at
`256162ba4119650411258c4776638458ad21a481` is not the source used for
the final pinned check. After adding the affine maps and modulo-eight
obstruction and Jacobian covering stage, the full `LeanLanglandDerivation`
library build completed successfully (7,555 Lake jobs). Local path overrides
are uncommitted; CI resolves the pinned Git dependencies normally.

Stages 4–7 prove the nearest-neighbor Laurent-to-elliptic map and inverse
on a specified open set, the quartic modulus-16 obstruction, the distinct
family invariant-discriminant factorizations, and failure of character
squaring to preserve level 40. The general projective-geometry conclusions
remain classical deductions, not formal Lean theorems.
Stage 8 applies Mathlib's projective-space cardinality theorem to the
rank-two and rank-three residue spaces and proves the scalar-quotient
index mismatch. The Dirac bit-incidence theorem is cited from a separate
repository at revision `6658231bc769bf31956f6f0f41c3eba37e3aa76e`;
it is not imported into this Lean library. The sublattice interpretation
of the counts and any Hecke operator relation remain unformalized.
The Stage 8 direct Lean compile passed with `-DwarningAsError=true`; the
full owner build completed 7,569 Lake jobs. Its printed theorem audits
contained only `propext`, `Classical.choice`, and `Quot.sound`.
Stage 9 proves `native_planar_restriction`,
`planar_character_uniform_in_third_direction`,
`isolated_plane_leaks_to_adjacent_layer`,
`physical_triple_refinement_changes_level`, and
`triple_pullback_not_transport_symmetry`. These use the pinned native
symbol and the classical real cosine triple-angle identity; none asserts
a surface-localized sector or a Hecke relation. The printed Stage 9 audits
contain only `propext`, `Classical.choice`, and `Quot.sound`.
Stage 10 imports `C19Core.Action` at the same pinned Core revision and
proves `substrate_texture_psi_expansion`,
`psi_texture_quadratic_lower_bound`, and
`normalized_texture_mass_floor`. The expansion retains the sixth-power
radial well and chi spring in the background energy. The positivity result
assumes nonnegative bond weights and a nonzero normalization
scale; fixed-magnitude specialization assumes every site's chi density
is `chi0²`. It is a quadratic-form bound, not an interface existence or
eigenmode theorem.
The established Dirac input is
`LeanDirac.substrate_action_mode_to_free_dirac` in public
LeanDiracDerivation revision `9b54f451301d18e31cd03aba5b3ec68f23e60e01`.
It is a uniform-vacuum action-tangent theorem with a finite-C19 remainder;
this project cites it rather than importing the separate Dirac package.
The two projects pin different Core commits, but the relevant `Action.lean`
blob is identical at both pins. No imported theorem here yet extends the
Dirac factorization to a nonuniform chi interface.
The full build including Stage 10 completed successfully (7,577 Lake jobs).
Its printed endpoint audits contain only `propext`, `Classical.choice`,
and `Quot.sound`; no `sorry` or custom axiom appears in the Lean source.
The full owner build including Stage 9 completed successfully (7,571 Lake
jobs); the source scan found no `sorry` or custom `axiom` declarations.
The full project build completed at 7,563 jobs with the pinned shared
environment. Printed audits of all new stage endpoints contained only
`propext`, `Classical.choice`, and `Quot.sound`. The exact count script
again matched 43 good primes through 199 and the recorded small-prime
coefficients; these checks are finite evidence.

The generic elliptic-curve modularity theorem and the eta-product identity
have **not** been applied in a formal proof. The classical binary-quartic
Jacobian theorem is used in the mathematical derivation, not formalized in
Lean. Point counts through 199 are exact finite computations only.
The labels are precise: Cremona **15a8** is LMFDB curve **15.a7**, whose
associated weight-2 newform is **15.2.a.a**. This identification is
externally established; we do not derive it from native dynamics.
Stages 11–13 use the pinned `C19Core.Extensions.InfiniteDynamics` native
gradients and centered step. Lean proves `native_layer_laplacian`,
`occupied_layer_matter_gradient`, `occupied_layer_chi_gradient`,
`occupied_rotation_is_native_step`, `occupied_rotation_freely_evolves`,
`occupied_rotation_chi_clock`, `occupied_quadratures_split`,
`rotating_layer_matter_force`, `rotating_layer_chi_force`,
`rotating_profile_native_forces`, `rotating_profile_freely_evolves`, and
`rotating_profile_chi_clock`. The last two assume
`RotatingProfileEquations`, explicitly the coupled recurrence at every
integer layer; no interface existence or surface mode is assumed as a
theorem. `occupied_quadratures_split` is an on-site response only, not a
full tangent spectrum. The finite-slab script is numerical evidence only.
The owner build completed 7,597 jobs using C19Core commit
`49a92eebe11889fa9c152906d7bf5aa3e10b93ff`. Printed Stage 11–13
endpoint audits contain only `propext`, `Classical.choice`, and
`Quot.sound`. A source scan found no `sorry` or custom `axiom`.
Stages 14–16 add `rotating_effective_global_floor`,
`rotating_effective_opposite_phase_vacuum`,
`opposite_phase_step_bond_energy`, `same_phase_step_bond_extra`,
`complex_layer_matter_force`, `native_phase_force_expansion`,
`native_phase_force_derivative`, `phase_operator_background_zero`,
`phase_bond_identity`, `same_phase_bond_negative_curvature`,
`axial_fourier_coefficients`, and
`axial_coefficients_recover_planar_symbol`. These are exact symbolic
statements from the pinned action or its C19 stencil. The global floor
belongs to the co-rotating auxiliary potential. The phase-curvature
theorem assumes an exact same-phase profile and the explicit inequality
`r 2 * u 2 < 2 * a * b`; finite numerical roots do not discharge that
existence premise. The axial tangent script omits other native vector
components. Infinite interface attainment, full stability, and a 2D
Dirac law remain outside the proved Lean scope.
The derivation now records a paper-level direct-method argument for an
infinite opposite-phase profile. Its diagonal compactness, lower
semicontinuity, strict positivity, and Euler-equation steps are not Lean
theorems. No explicit infinite profile or full stability certificate is
available.
Stage 17 adds `wedge_affine_expansion`,
`occupied_wedge_tangent_components`, `occupied_wedge_expansion`, and
`complex_normSq_symmetric_second`. The last theorem is scalar; applying
it componentwise to a bond yields the required background-area pairing.
It is not a completed full-component spectral operator.
The full owner build through Stage 17 completed 7,605 jobs under the
pinned shared environment. Direct `#print axioms` checks for the Stage
14–17 endpoints reported only `propext`, `Classical.choice`, and
`Quot.sound`; a Lean source scan found no `sorry` or custom `axiom`.
Stage 18 adds `three_covering_determinants`,
`three_covering_matrices_distinct`, `scalar_refinement_composition`,
`scalar_refinement_no_hecke_square`,
`covering_transfer_commutator_at_quarter`,
`unweighted_covering_transfer_not_transport_symmetry`,
`positive_covering_transfer_not_transport_symmetry`, and
`nearest_covering_commutator_at_quarter`. The covering maps are explicit
rank-two determinant-two preparations. Their interpretation as the
three parity sublattices is elementary but not encoded as a sublattice
classification theorem in Lean. The noncommutation theorem applies to
the whole torus-function space with fixed weights; it does not classify
other native state spaces or dynamically variable correspondences.
The full owner build through Stage 18 completed 7,607 jobs with the
pinned shared environment. Its printed endpoint axiom audits contain
only `propext`, `Classical.choice`, and `Quot.sound`. The Lean source
scan again found no `sorry` or custom `axiom`.

Stage 19 reconstructs the ideal divisor-clock phase-return arithmetic as a
control inspired by `LeanCubicalZetaDerivation`. The statements
`divisor_clock_return_iff`, `divisor_readout_composition`,
`divisor_readout_coprime_product`, `divisor_readout_idempotent`, and
`divisor_readout_no_hecke_square` are proved in Lean. Printed axioms are
only `propext`, `Classical.choice`, and `Quot.sound`. The clock period and
readout are prepared definitions, not derived symmetries of the C19Core
action. See `CLOCK_BRIDGE.md` for source and scope details.
The full owner build through Stage 19 completed 7,609 jobs with pinned
C19Core `49a92eebe11889fa9c152906d7bf5aa3e10b93ff` and the shared
environment. A Lean source scan found no `sorry`, `admit`, or custom `axiom`.

Stage 20 imports the action-derived `C19Core.Extensions.InfiniteDynamics`
gradient and next-state definitions. `native_first_product_gradient` and
`native_first_product_step` prove the exact one-face bilinear response
for explicit initial fields. `cubic_character_product`,
`cubic_character_power`, and `quarter_character_product_changes_level`
prove the Fourier product and harmonic identities and a level-changing
quarter-mode control. Their printed axiom
sets contain only `propext`, `Classical.choice`, and `Quot.sound`.
The full owner build through Stage 20 completed 7,611 jobs with pinned
C19Core `49a92eebe11889fa9c152906d7bf5aa3e10b93ff` and the shared
environment. A source scan found no `sorry`, `admit`, or custom `axiom`.

The chi feedback control adds `native_chi_face_gradient`,
`native_chi_face_step`, and `c19_reverse_path_weight_square_sum` to
Stage 20. They use the pinned chi gradient, centered update, and exact
18-direction weights. Their printed axiom sets contain only `propext`,
`Classical.choice`, and `Quot.sound`. No full chi return is claimed.

Stage 21 proves `chi_neighbor_two_bond_return` for the weighted spatial
neighbor-transfer operator acting twice on a point source. This is an exact
stencil identity with coefficient 36, not a theorem about the full two-step
action evolution or prime-indexed Hecke return. Its printed axiom set contains
only `propext`, `Classical.choice`, and `Quot.sound`. See
`MECHANISM_SCREEN.md` for the ten-candidate test ledger.
The full owner build through Stage 21 completed 7,613 jobs with pinned
C19Core `49a92eebe11889fa9c152906d7bf5aa3e10b93ff` in the shared
environment. The Lean source scan found no `sorry`, `admit`, or custom
`axiom`; `git diff --check` passed. The independent point-count script
matched 43 good primes through 199, which is evidence only.

Stage 22 proves `first_chi_neighbor_step`,
`native_total_neighbor_weight`, `first_chi_neighbor_weighted_sum`, and
`second_chi_source_response`. The last theorem uses the actual two centered
updates; its local force is defined directly from the pinned regulator and
matter/area gradients. The printed axiom sets contain only `propext`,
`Classical.choice`, and `Quot.sound`. The explicit expansion of that local
force is checked independently by `scripts/check_two_step_response.py` at
three exact-rational launch settings; it is not separately formalized in
Lean. See the derivation for the precise formulas.
The full owner build through Stage 22 completed 7,615 jobs with pinned
C19Core `49a92eebe11889fa9c152906d7bf5aa3e10b93ff` in the shared
environment. `git diff --check` passed and the Lean source scan found no
`sorry`, `admit`, or custom `axiom`.

Stage 23 proves `spin_turn_even`, `spin_turn_odd`,
`spin_turn_seven_equals_eleven`,
`spin_turn_assignment_fails_hecke_square_two`, and
`spin_signed_three_covers_not_transport_symmetry`. These test the exact
endpoint law proved externally in LeanDiracDerivation at
`76cd3496654f598c2e90181df35bd749c8364624`; that external theorem
is read and cited but not imported into the owner build. The signed-cover
result uses Stage 18's action-derived transport commutator. All printed
Stage 23 axioms are `propext`, `Classical.choice`, and `Quot.sound`.
The full owner build through Stage 23 completed 7,617 jobs in the shared
environment with pinned C19Core `49a92eebe11889fa9c152906d7bf5aa3e10b93ff`.
`git diff --check` passed and the Lean source scan found no `sorry`,
`admit`, or custom `axiom`. The point-count script confirmed the test
values `a_7=0`, `a_11=-4`; the finite-slab interface script returned the
previous reduced axial candidates, not a full surface spinor theorem.

Stage 24 proves `isolated_two_copy_plane_leak`,
`nonzero_copy_cannot_stay_on_single_plane`, and
`occupied_transverse_chi_wedge_tangent_zero`. The two-copy labeling
matches the separate Dirac classification, but the Stage 24 transport
is a componentwise C19 Laplacian control, not an imported wall-spinor
Hamiltonian. Printed axioms are only `propext`, `Classical.choice`,
and `Quot.sound`.

`scripts/check_full_wall_tangent.py` is a numerical finite-slab test of
the complete co-rotating native-field Hessian, not a Lean theorem or
infinite-wall proof. It checks the older restricted blocks, matrix
symmetry and a separately calculated transverse-chi block. At 48,
64 and 80 layers, the lowest opposite-phase level remains approximately
`-15.52802815`; a Gaussian test gives a negative Rayleigh quotient.
The numerical eigenmode pairs are real/imaginary field modes, not
identified Dirac minus/plus copies. Negative co-rotating curvature
does not alone prove time-domain instability.
The full owner build through Stage 24 completed 7,619 jobs with pinned
C19Core `49a92eebe11889fa9c152906d7bf5aa3e10b93ff` in the shared
environment. `git diff --check` passed; the Lean source scan found no
`sorry`, `admit`, or custom `axiom`.

Stage 25 proves `occupied_phase_chi_density`,
`occupied_phase_psi_density`, `occupied_phase_wedge`,
`phase_rot_unit`, `phase_rot_pi`,
`occupied_phase_onsite_constant`, `occupied_phase_bond_sign_step`,
`occupied_phase_bond_closed_form`,
`occupied_phase_bond_rotation_invariant`,
`phase_wall_site_endpoint`, `equal_step_energy_is_bond_sum`,
`phase_step_cost_bound`, `equal_step_phase_wall_energy_bound`,
`equal_step_phase_wall_energy_arbitrarily_small`, and
`opposite_sign_step_is_not_full_phase_minimum`. The bond formula is
the explicit normal-direction restriction with native C19 weights;
a general theorem equating it with the infinite planar action is not
claimed. All printed endpoint axiom sets contain only `propext`,
`Classical.choice`, and `Quot.sound`.

The uniform occupied bulk numerical control has zero force and no
negative full-component finite-slab levels at 48 and 80 layers, within
about `1e-10` numerical precision. This is not a surface-mode proof.
`scripts/check_phase_wall_energy.py` reproduces the finite-width
energy values; the arbitrary-small bound itself is formalized in Lean.
The full owner build through Stage 25 completed 7,633 jobs with pinned
C19Core `49a92eebe11889fa9c152906d7bf5aa3e10b93ff` in the shared
environment. `git diff --check` passed and the Lean source scan found
no `sorry`, `admit`, or custom `axiom`.

Stage 26 proves `live_core_wedge_tangent_components`,
`copied_input_middle_wedge`, `copied_input_requires_axial_matter`,
`dressed_core_wedge_tangent_zero`,
`parallel_matter_wedge_unchanged`,
`parallel_matter_area_lap_unchanged`,
`parallel_core_matter_density`,
`parallel_core_matter_gradient_zero`, and
`parallel_core_matter_gradient_two`. The last two use the native
action-derived matter gradient, not a fitted force. All printed axiom
sets contain only `propext`, `Classical.choice`, and `Quot.sound`.
The full owner build through Stage 26 completed 7,635 jobs with pinned
C19Core `49a92eebe11889fa9c152906d7bf5aa3e10b93ff`. The Python
probe reproduces its periodic finite-time controls from included code
and needs only NumPy and SciPy. Numerical localized-core existence and
long-time stability are not Lean theorems. Neither an occupied cubical
spinor embedding nor an invariant eight-component sector has been proved.

Stage 27 proves `core_frame_wedge`, `core_chi_frame_density`,
`core_psi_frame_density`, `core_frame_matter_adjoint`,
`core_frame_chi_adjoint`, `core_chi_frame_lap`,
`core_area_frame_lap`, `core_frame_area_lap`,
`core_frame_matter_gradient`, `core_frame_chi_gradient`, and
`core_frame_native_next`. The last three are exact action-derived
infinite-lattice covariance statements; the proof imports the pinned
C19Core gradients and stencil. Every printed axiom set contains only
`propext`, `Classical.choice`, and `Quot.sound`. The finite-box analytic
tangent and Krylov rank test in `scripts/check_live_core_tangent.py` is
numerical, not a Lean theorem or a proof of a complete occupied Dirac
sector. An infinite-lattice derivative theorem, invariant sector, and
intertwining map remain unproved.

Stage 28 proves `siteShift_neighbor`, `shift_lap`, `shift_area_lap`,
`shift_gradP`, `shift_gradC`, `shift_next`, `shift_composition`,
`prime_translation_not_multiplicative`, and
`prime_two_translation_no_hecke_return`. `shift_next` concerns the complete
action-derived nonlinear update on arbitrary infinite-lattice fields.
The two Hecke tests concern only single-axis translations indexed by
integer distance, with a finitely supported point matter field as witness.
No claim is made about all translation combinations, dressed operators,
or a modular correspondence. All printed axiom sets contain only
`propext`, `Classical.choice`, and `Quot.sound`.

Stage 29 proves `inverse_pair_two_returns`,
`cover_commutator_at_one_neg_one`,
`cover_commutator_at_neg_one_one`,
`fixed_weight_covers_transport_only_if_zero`,
`opposite_quarter_cover_commutator`,
`third_selected_cover_commutator`,
`selected_level_fixed_cover_weights_vanish`,
`selected_level_no_fixed_cover_weights`,
`small_curve_two_affine_count`, and `small_curve_two_trace`.
The inverse-pair identity is abstract linear algebra; this repository
does **not** import the separate Dirac rotor theorem or construct a native
prime-indexed operation. The fixed-weight no-go uses the exact pinned C19
transport symbol and three physical unit-torus witnesses on level 40.
It excludes constant complex branch weights on the three specified bare
index-two covers, not chi-dependent or structurally different covers.
The prime-two point count is for the small Jacobian model, not the
possibly bad affine quartic model at two. All printed axiom sets contain
only `propext`, `Classical.choice`, and `Quot.sound`. The independent
exact-fraction check is `scripts/check_spin_route_screen.py`.

Stage 30 proves `small_curve_seven_affine_count`,
`small_curve_seven_trace`, and
`fixed_inverse_spin_powers_miss_two_or_seven`. The arithmetic count is
for the small Jacobian model at the good prime seven. The final theorem
is an exact obstruction to **one fixed inverse route** with the proposed
power indexing; it does not quantify over all native Hecke candidates.

Stage 31 proves `transverse_core_wedge_tangent`,
`transverse_matter_area_adjoint`,
`transverse_chi_area_adjoint`,
`transverse_psi_area_adjoint`, and
`occupied_psi_middle_area_adjoint_zero` directly from the native wedge
and area adjoint. These are local first-order channel identities, not a
formalized derivative of the full infinite-lattice update. All printed
axiom sets for Stages 30–31 contain only `propext`, `Classical.choice`,
and `Quot.sound`. `scripts/check_chi_dressed_sector.py` and
`scripts/check_radial_tangent_modes.py` are finite periodic-box numerical
controls; their eigenspaces are not a Lean-proved occupied Dirac fiber.

Stage 32 proves `parity_wedge`, `parity_chi_density`,
`parity_psi_density`, `parity_matter_adjoint`,
`parity_chi_adjoint`, `parity_chi_lap`, `parity_area_lap`,
`parity_field_area_lap`, `parity_gradP`, `parity_gradC`,
`parity_native_next`, `parity_involution`,
`parity_fixes_live_profile`, `parity_flips_transverse_profile`,
`parity_odd_has_transverse_support`,
`parity_perturbed_live_profile`, and
`opposite_transverse_updates_are_parity_partners`, and
`paired_update_even_channels_equal`. The exact nonlinear
symmetry holds for arbitrary infinite-lattice fields from the pinned
action-derived update. It fixes the prepared core and identifies the
transverse chi/matter odd support. A formal theorem that differentiates
this symmetry to the full tangent is still absent. Parity is not a
spin-1/2 or eight-component Dirac representation. Printed endpoint
axiom sets contain only `propext`, `Classical.choice`, and `Quot.sound`.

Stage 33 proves `dark_matter_area_variation_zero`,
`dark_matter_area_feedback_zero`, `bright_matter_area_feedback`,
`bright_matter_area_feedback_nonzero`,
`parity_commutes_with_translation`,
`parity_decorated_shift_next`,
`parity_decorated_shift_composition`, and
`parity_decorated_shift_two_three_not_multiplicative` from the pinned
action and previously verified native symmetry. The bright/dark split
is local area feedback only. The parity-decorated shift theorem excludes
one explicit prime-route candidate, not all native correspondences.
Printed axiom sets contain only `propext`, `Classical.choice`, and
`Quot.sound`. The `check_full_transverse_spectrum.py` results are
finite-box numerical controls, not Lean theorems. The free Dirac readout
at separate `LeanDiracDerivation` commit
`76cd3496654f598c2e90181df35bd749c8364624` is reviewed, not
imported into this build or extended to the occupied core.

Stage 34 proves `transverse_area_adjoint_not_complex_linear`,
`clock_rescaling_keeps_area_antilinearity`,
`nambu_area_chi_physical`, `nambu_area_chi_add`,
`nambu_area_chi_smul`, `physical_nambu_not_closed_under_I`,
`readout_conjugated_shift_composition`, and
`readout_conjugated_shift_not_coprime_hecke`. The first two are
conditional local theorems with a nonzero background area channel;
they do not assert that every subspace of the full tangent fails to
admit a new complex structure. The doubled coordinate only linearizes
this local response. The readout-conjugated translation no-go applies
to reversible coordinate changes of bare translations, not new
chi-driven operations. The finite-box script independently finds
nonzero background area and nonzero complex-linearity defects in the
prepared numerical core. Printed axiom sets contain only `propext`,
`Classical.choice`, and `Quot.sound`.
