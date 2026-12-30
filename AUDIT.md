# Theorem and assumption audit

`Stage1Spectrum.lean` imports the action-derived stencil symbol from
`C19Core.Extensions.Stencil`. Its own proved statements are algebraic:
`planar_symbol`, `prepared_quarter_wave`, `torus_level_iff`,
`quartic_factor`, `y_discriminant`, `binary_quartic_I`,
`binary_quartic_J`, `quartic_discriminant_numerator`,
`fiber_discriminant_factor`, `fiber_discriminant_coefficients`,
`family_quartic_I`, `family_quartic_J`, and
`exceptional_parameter_factor`.

No `sorry` or custom axiom appears in the source. These proofs were checked
with warnings as errors against the existing local C19Core build at
`256162ba4119650411258c4776638458ad21a481`. The C19Core source pinned
by C19Workspace is `49a92eebe11889fa9c152906d7bf5aa3e10b93ff`;
its stencil and geometry files match the available local source, but its
`Action.lean` differs by one removed line. A full build against the precise
pin is pending because `lake update` could not resolve `github.com` in this
environment. Do not describe the current compilation as a verified pinned
build. The algebraic stage compiled successfully on this provisional path;
the printed dependency audits for the first stage contained only `propext`,
`Classical.choice`, and `Quot.sound`. Recheck after subsequent edits.

The generic elliptic-curve modularity theorem, the proposed identification
with curve 15a8 and the eta-product identity have **not** been applied in a
formal proof. Point counts through 199 are exact finite computations only.
