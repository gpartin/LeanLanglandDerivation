import LeanLanglandDerivation.Stage7FamilyComparison
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! A rank control for the proposed bit-incidence Hecke construction.
The Dirac cube has three signed bit flips and its Kähler--Dirac square is
three times the identity (proved in LeanDirac/NativeC19CliffordRoot.lean).
Here we test the different, prime-indexed claim that two index-p lattice
refinements can return to the original lattice up to scalar multiplication.
This is arithmetic of the native three-dimensional lattice, not a new
field equation or a definition of a Hecke operator. -/

namespace LeanLanglandDerivation

open scoped LinearAlgebra.Projectivization

/-- Projective directions of a rank-two lattice modulo a prime: the
candidate intermediate index-`p` refinements number `p+1`. The geometric
identification with sublattices is not asserted by this theorem. -/
theorem planar_projective_direction_count (p : ℕ) [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) = p + 1 := by
  rw [Projectivization.card_of_finrank_two (ZMod p) (Fin 2 → ZMod p) (by simp)]
  simp

/-- The full native three-axis lattice has `p²+p+1` directions modulo `p`.
This count already differs from the GL₂ intermediate count. -/
theorem native_projective_direction_count (p : ℕ) [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 3 → ZMod p)) = p ^ 2 + p + 1 := by
  have hdim : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by simp
  rw [Projectivization.card_of_finrank (ZMod p) (Fin 3 → ZMod p) hdim]
  norm_num [Finset.sum_range_succ]
  ring

theorem planar_direction_excess (p : ℕ) [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) - 1 = p := by
  rw [planar_projective_direction_count]
  omega

theorem native_direction_excess (p : ℕ) [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 3 → ZMod p)) - 1 = p ^ 2 + p := by
  rw [native_projective_direction_count]
  omega

/-- The fixed three Dirac bit crossings equal the number of planar
intermediate prime directions only for `p=2`. This numerical coincidence
cannot by itself supply a prime-indexed family. -/
theorem dirac_three_bits_match_planar_directions_iff_two
    (p : ℕ) [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) = 3 ↔ p = 2 := by
  rw [planar_projective_direction_count]
  omega

/-- The quotient of the rank-two coordinate lattice by scalar multiplication
by `p` has `p²` residue classes. -/
theorem planar_scalar_quotient_card (p : ℕ) :
    Nat.card (Fin 2 → ZMod p) = p ^ 2 := by
  simp [Nat.card_fun, Nat.card_zmod]

/-- The same scalar refinement of the native rank-three coordinate lattice
has `p³` residue classes. -/
theorem native_scalar_quotient_card (p : ℕ) :
    Nat.card (Fin 3 → ZMod p) = p ^ 3 := by
  simp [Nat.card_fun, Nat.card_zmod]

/-- For every nontrivial refinement, a scalar return in rank three cannot
be the endpoint of only two index-`p` steps: their total index is `p²`.
This excludes the literal scalar-return explanation of a GL₂-style `p I`
term on the full three-dimensional lattice, not other correspondences. -/
theorem native_scalar_return_not_two_index_steps (p : ℕ) (hp : 2 ≤ p) :
    Nat.card (Fin 3 → ZMod p) ≠ p * p := by
  rw [native_scalar_quotient_card]
  nlinarith [show 0 < p * p by positivity]

/-- The planar preparation has the required index matching for two steps;
matching indices alone does not establish a Hecke relation. -/
theorem planar_scalar_return_index_matches_two_steps (p : ℕ) :
    Nat.card (Fin 2 → ZMod p) = p * p := by
  rw [planar_scalar_quotient_card]
  ring

#print axioms planar_scalar_quotient_card
#print axioms native_scalar_quotient_card
#print axioms native_scalar_return_not_two_index_steps
#print axioms planar_projective_direction_count
#print axioms native_projective_direction_count
#print axioms dirac_three_bits_match_planar_directions_iff_two

end LeanLanglandDerivation
