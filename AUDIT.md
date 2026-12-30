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

No `sorry` or custom axiom appears in the source. A source archive of the
exact C19Workspace pin `49a92eebe11889fa9c152906d7bf5aa3e10b93ff`
was built locally through the shared Mathlib package cache: 7,545 Lake jobs
completed, including `C19Core.Extensions.Stencil`. The current stage then
compiled against that pinned build with `-DwarningAsError=true`. Its printed
audits for the native symbol, torus equivalence, quartic factor, family
factor and exceptional-parameter factor contained only `propext`,
`Classical.choice`, and `Quot.sound`.

This local build used a path manifest because the sandbox could not resolve
`github.com`. The portable project `lakefile.toml` pins the same C19Core
revision by Git for normal CI. The full project library build is being checked
separately. The cached C19Core checkout at
`256162ba4119650411258c4776638458ad21a481` is not the source used for
the final pinned check. After adding the affine maps and modulo-eight
obstruction, the full `LeanLanglandDerivation` library build completed
successfully (7,553 Lake jobs). The local path manifest is a build
adapter and is not committed; CI resolves the pinned Git dependency normally.

The generic elliptic-curve modularity theorem, the proposed identification
with the equation `y²+xy+y=x³+x²`, and the eta-product identity have **not**
been applied in a formal proof. Point counts through 199 are exact finite
computations only. The informal label “15a8” is ambiguous across Cremona and
LMFDB numbering; the equation and `j=−1/15` are the unambiguous targets.
