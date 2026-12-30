# Red-team review

1. The native symbol's cosine expansion has a pre-existing Lean proof in
   LeanLorentzInvariance. The local stage follows that proof pattern. It does
   not create independent evidence for a new correspondence.
2. A spectral level is selected by analysis, not demonstrated to be selected
   by the native two-field dynamics. The quarter-wave mode is explicit
   preparation.
3. **The projective spectral curve has no `ℚ₂` point.** The primitive
   quadratic factors have residues `1`, `5`, or `6` modulo eight; their
   products cannot vanish. Hence the spectral curve is not isomorphic over
   `ℚ` to the proposed elliptic curve. Its Jacobian may still be that curve;
   establish this without assuming a rational point. The standard
   binary-quartic theorem gives the Jacobian mathematically, and Stage 3
   verifies a covering-map equation; full projective formalization remains.
4. Lang's finite-field theorem explains equal projective counts at all
   primes of common good reduction once the Jacobian identification applies.
   The small model yields multiplicative factors at 3 and 5. Equality with
   the specific eta-product L-function still needs its modular-form
   identification; finite coefficient matches cannot replace that theorem.
5. A nearest-neighbor square lattice yields the **same Jacobian** at another
   prepared spectral level. Its curve has a rational boundary point, whereas
   the selected C19 curve has no `ℚ₂` point. The genus-one/modular arithmetic
   is thus not specific to C19; the selected torsor and family degeneration
   pattern distinguish these examples. The C19 algebraic level 46 has a
   rational point, so the local obstruction is not forced by the stencil.
6. The quartic itself admits a primitive square solution modulo eight;
   modulus 16 is needed for that model. Stage 5 checks the signed polynomial
   and residue sets. The local-field normalization argument is still not Lean.
7. Character squaring changes level 40 to 64 at the prepared point. No native
   prime-indexed translation/refinement operators satisfying Hecke relations
   have been found or formalized. This counterexample only excludes literal
   Fourier powering, not every possible correspondence.

The modular identification is externally known for Cremona 15a8 / LMFDB
15.a7 and newform 15.2.a.a; it is not proved in Lean. The strongest next
formal step is the projective genus-one/Jacobian bridge without a rational
point assumption. The genuinely native Hecke mechanism remains open.
