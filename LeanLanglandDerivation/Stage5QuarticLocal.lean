import LeanLanglandDerivation.Stage2LocalObstruction

/-! The quartic model needs modulus 16: modulus 8 alone admits a
primitive-coordinate square residue. -/
namespace LeanLanglandDerivation

def primitive16 (a b : Fin 16) : Prop :=
  a.val % 2 = 1 ∨ b.val % 2 = 1

/-- Coefficients -8,-10,-8 reduce to 8,6,8 modulo 16. -/
def quarticResidue16 (a b : Fin 16) : Nat :=
  (3*a.val^4 + 8*a.val^3*b.val + 6*a.val^2*b.val^2 +
    8*a.val*b.val^3 + 3*b.val^4) % 16

/-- The residue polynomial is exactly the native signed homogeneous
quartic modulo 16, not an independently chosen test expression. -/
theorem signed_quartic_residue16 (x z : ℤ) :
    (3*x^4-8*x^3*z-10*x^2*z^2-8*x*z^3+3*z^4) % 16 =
      (3*x^4+8*x^3*z+6*x^2*z^2+8*x*z^3+3*z^4) % 16 := by
  have e :
      3*x^4-8*x^3*z-10*x^2*z^2-8*x*z^3+3*z^4 =
        (3*x^4+8*x^3*z+6*x^2*z^2+8*x*z^3+3*z^4) -
          16*(x^3*z+x^2*z^2+x*z^3) := by ring
  rw [e]
  omega

theorem primitive_quartic_residue16 :
    ∀ a b : Fin 16, primitive16 a b →
      quarticResidue16 a b = 3 ∨ quarticResidue16 a b = 11 ∨
      quarticResidue16 a b = 12 := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [primitive16, quarticResidue16]

theorem square_residue16 :
    ∀ v : Fin 16, v.val^2 % 16 = 0 ∨ v.val^2 % 16 = 1 ∨
      v.val^2 % 16 = 4 ∨ v.val^2 % 16 = 9 := by
  intro v
  fin_cases v <;> norm_num

theorem no_primitive_quartic_solution_mod16 (a b v : Fin 16)
    (hab : primitive16 a b) :
    quarticResidue16 a b ≠ v.val^2 % 16 := by
  have hq := primitive_quartic_residue16 a b hab
  have hs := square_residue16 v
  rcases hq with hq | hq | hq <;>
    rcases hs with hs | hs | hs | hs <;> omega

/-- The weaker modulus-eight square test really does have a solution. -/
theorem quartic_mod8_square_witness :
    ((3 - 8 - 10 - 8 + 3 : ℤ) % 8) = ((2:ℤ)^2 % 8) := by
  norm_num

#print axioms no_primitive_quartic_solution_mod16
#print axioms signed_quartic_residue16

end LeanLanglandDerivation
