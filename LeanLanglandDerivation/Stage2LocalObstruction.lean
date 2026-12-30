import Mathlib.Tactic

/-! The primitive projective curve is locally obstructed modulo eight. -/
namespace LeanLanglandDerivation

def primitiveResidues (a b : Fin 8) : Prop :=
  a.val % 2 = 1 ∨ b.val % 2 = 1

def quadraticResidue (a b : Fin 8) : Nat :=
  (a.val^2 + 4*a.val*b.val + b.val^2) % 8

/-- The exact set of possible quadratic-factor residues for a projective
coordinate pair that is primitive at two. -/
theorem primitive_factor_residues :
    ∀ a b : Fin 8, primitiveResidues a b →
      quadraticResidue a b = 1 ∨ quadraticResidue a b = 5 ∨
      quadraticResidue a b = 6 := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [primitiveResidues, quadraticResidue]

theorem allowed_residue_products (a b : Nat)
    (ha : a = 1 ∨ a = 5 ∨ a = 6)
    (hb : b = 1 ∨ b = 5 ∨ b = 6) : (a*b) % 8 ≠ 0 := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    subst a <;> subst b <;> norm_num

/-- No pair of primitive projective-coordinate pairs satisfies the
homogenized level-40 equation modulo eight. Its 16XYZW term vanishes there. -/
theorem no_primitive_projective_solution_mod8 (X Z Y W : Fin 8)
    (hXZ : primitiveResidues X Z) (hYW : primitiveResidues Y W) :
    ((X.val^2+4*X.val*Z.val+Z.val^2)*
      (Y.val^2+4*Y.val*W.val+W.val^2)) % 8 ≠ 0 := by
  have hX := primitive_factor_residues X Z hXZ
  have hY := primitive_factor_residues Y W hYW
  rw [Nat.mul_mod]
  exact allowed_residue_products _ _ hX hY

#print axioms no_primitive_projective_solution_mod8

end LeanLanglandDerivation
