# Exact stencil to arithmetic curve

C19Core pin: `49a92eebe11889fa9c152906d7bf5aa3e10b93ff`; Lean 4.36.0;
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` through C19Workspace.
The six face offsets have weight 2 and the twelve edge offsets have weight 1.
The exact native transport symbol is the weighted sum of squared differences
of lattice characters. Pairing opposite offsets and using cosine addition
gives

`λ = 48 − 8(cx+cy+cz) − 8(cx cy+cx cz+cy cz)`.

On `kz=0`, this is `40 − 16(cx+cy) − 8 cx cy`. The deliberately prepared
`kx=ky=π/2` mode has `cx=cy=0`, hence `λ=40` and `19²+λ=401`.
The exact sum-to-cosine identity is proved from the finite 18-offset
C19Core symbol in `native_symbol_cartesian`. This proof follows the already
published `LeanLorentz.transport_cartesian` pattern at commit
`cac88cf1bc98873871b50d9416b58c112087788f`; it is reused mathematics,
not an independently discovered correspondence.

For nonzero complex `x,y`, put `cx=(x+x⁻¹)/2`, `cy=(y+y⁻¹)/2`.
Algebraic rearrangement gives the level family

`(x²+4x+1)(y²+4y+1)=(36−λ/2)xy`.

At `λ=40`, the right coefficient is 16. This equation is valid on the
complex torus; its physical momenta lie on the unit-circle real locus. The
closure in `P¹×P¹` adds points and is not itself a new physical state.

As a quadratic in `y`, the level-40 equation has discriminant
`4(3x⁴−8x³−10x²−8x+3)`. The quartic factors as
`(x²−4x+1)(3x²+4x+3)`. Direct invariant arithmetic gives `I=16`,
`J=−20608`, and `4I³−J²=−424673280 ≠ 0`. The proposed short
Weierstrass equation is `Y²=X³−432X+556416`; its verified `j` candidate
is `−1/15`. A birational map, smooth compactification proof and Jacobian
identification are still needed before treating that equation as derived.

For the family put `t=36−λ/2`. Its quadratic-in-`y` discriminant factors as
`(−tx+2x²+8x+2)(−tx+6x²+24x+6)`.
Independent symbolic calculation of its discriminant in `x` yields
`256 t⁴(t−36)(t−12)²(t−4)`. Thus `λ=0,48,64,72` are candidate
exceptional levels. The family discriminant formula and fiber classification
remain to be formalized; the Lean theorem currently proves the elementary
factorization and roots of the displayed polynomial.

The expanded family quartic has coefficients `(12,96−8t,
t²−32t+216,96−8t,12)`. Its binary-quartic invariants are
`I=t⁴−64t³+1264t²−9216t+20736` and
`J=−2(t²−32t+144)(t⁴−64t³+1240t²−9216t+20736)`.
Lean proves these polynomial identities. The corresponding
`4I³−J²=6912 t⁴(t−36)(t−12)²(t−4)` was computed independently;
it is not yet a Lean theorem.

As a control, a face-only stencil with the same face weights has symbol
`4((1−cx)+(1−cy)+(1−cz))`, bounded above by 24 on real momenta; it cannot
reach the native `λ=40` level. This fixed-normalization comparison does not
show that genus-one dispersion curves are unique to C19. Comparable levels
and alternative stencils still require investigation.
