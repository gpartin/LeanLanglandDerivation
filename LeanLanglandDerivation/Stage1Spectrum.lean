import C19Core.Extensions.Stencil
import Mathlib.Tactic

/-! Exact algebraic consequences of the C19 stencil dispersion. The variables
in the spectral curve are algebraic coordinates; no physical dynamics choose a
point on the curve. -/

namespace LeanLanglandDerivation

def cosineSymbol (cx cy cz : ℝ) : ℝ :=
  48 - 8 * (cx + cy + cz) - 8 * (cx*cy + cx*cz + cy*cz)

def planarSymbol (cx cy : ℝ) : ℝ := cosineSymbol cx cy 1

theorem planar_symbol (cx cy : ℝ) :
    planarSymbol cx cy = 40 - 16 * (cx + cy) - 8 * cx*cy := by
  unfold planarSymbol cosineSymbol
  ring

theorem prepared_quarter_wave : planarSymbol 0 0 = 40 := by
  norm_num [planarSymbol, cosineSymbol]

theorem prepared_frequency_square : (19 : ℤ)^2 + 40 = 401 := by norm_num

def algebraicLevel (level x y : ℂ) : Prop :=
  (x^2+4*x+1)*(y^2+4*y+1) = (36-level/2)*x*y

noncomputable def cosineCoordinate (x : ℂ) : ℂ := (x+1/x)/2

/-- The complex torus form of the exact planar cosine formula. -/
theorem torus_level_iff (level x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ((40 : ℂ) - 16*(cosineCoordinate x+cosineCoordinate y)
      - 8*cosineCoordinate x*cosineCoordinate y = level) ↔
      algebraicLevel level x y := by
  unfold cosineCoordinate algebraicLevel
  constructor
  · intro h
    field_simp [hx, hy] at h
    linear_combination (-1/8:ℂ) * h
  · intro h
    field_simp [hx, hy]
    linear_combination (-8:ℂ) * h

theorem quarter_wave_curve : algebraicLevel (40:ℂ) Complex.I Complex.I := by
  simp only [algebraicLevel, Complex.I_sq]
  ring

def quartic (x : ℚ) : ℚ := 3*x^4-8*x^3-10*x^2-8*x+3

theorem quartic_factor (x : ℚ) :
    quartic x = (x^2-4*x+1)*(3*x^2+4*x+3) := by
  unfold quartic
  ring

theorem y_discriminant (x : ℚ) :
    (4*(x^2+1))^2 - 4*(x^2+4*x+1)^2 = 4*quartic x := by
  unfold quartic
  ring

theorem binary_quartic_I :
    (12*3*3 - 3*(-8)*(-8) + (-10)^2 : ℤ) = 16 := by norm_num

theorem binary_quartic_J :
    (72*3*(-10)*3 + 9*(-8)*(-10)*(-8) - 27*3*(-8)^2
      - 27*(-8)^2*3 - 2*(-10)^3 : ℤ) = -20608 := by norm_num

theorem quartic_discriminant_numerator :
    (4*16^3 - (-20608)^2 : ℤ) = -424673280 := by norm_num

/-- Discriminant of the quadratic in y at family parameter t = 36 - λ/2. -/
def fiberYDiscriminant (t x : ℚ) : ℚ :=
  (4*(x^2+4*x+1)-t*x)^2 - 4*(x^2+4*x+1)^2

theorem fiber_discriminant_factor (t x : ℚ) :
    fiberYDiscriminant t x =
      (-t*x+2*x^2+8*x+2)*(-t*x+6*x^2+24*x+6) := by
  unfold fiberYDiscriminant
  ring

theorem fiber_discriminant_coefficients (t x : ℚ) :
    fiberYDiscriminant t x =
      12*x^4 + (96-8*t)*x^3 + (t^2-32*t+216)*x^2 +
      (96-8*t)*x+12 := by
  unfold fiberYDiscriminant
  ring

theorem family_quartic_I (t : ℚ) :
    12*12*12 - 3*(96-8*t)^2 + (t^2-32*t+216)^2 =
      t^4-64*t^3+1264*t^2-9216*t+20736 := by ring

theorem family_quartic_J (t : ℚ) :
    72*12*(t^2-32*t+216)*12 +
      9*(96-8*t)^2*(t^2-32*t+216) -
      54*12*(96-8*t)^2 - 2*(t^2-32*t+216)^3 =
      -2*(t^2-32*t+144)*
        (t^4-64*t^3+1240*t^2-9216*t+20736) := by ring

theorem exceptional_parameter_factor (t : ℚ) :
    256*t^4*(t-36)*(t-12)^2*(t-4) = 0 ↔
      t = 0 ∨ t = 36 ∨ t = 12 ∨ t = 4 := by
  simp only [mul_eq_zero, sub_eq_zero]
  simp
  rw [sub_eq_zero]
  tauto

#print axioms torus_level_iff
#print axioms quartic_factor
#print axioms fiber_discriminant_factor
#print axioms exceptional_parameter_factor

end LeanLanglandDerivation
