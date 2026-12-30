import C19Core.Extensions.Stencil
import Mathlib.Tactic

/-! Exact algebraic consequences of the C19 stencil dispersion. The variables
in the spectral curve are algebraic coordinates; no physical dynamics choose a
point on the curve. -/

namespace LeanLanglandDerivation

set_option maxHeartbeats 1800000 in
/-- Exact finite weighted C19 sum, with no continuum approximation. Proof
pattern from LeanLorentz.transport_cartesian at cac88cf1bc98873871b50d9416b58c112087788f. -/
theorem native_symbol_cartesian (k : LeanDirac.LatticeMomentum) :
    LeanDirac.c19TransportSymbol k =
      48 - 8 * (Real.cos (k 0) + Real.cos (k 1) + Real.cos (k 2) +
        Real.cos (k 0) * Real.cos (k 1) +
        Real.cos (k 0) * Real.cos (k 2) +
        Real.cos (k 1) * Real.cos (k 2)) := by
  simp only [LeanDirac.c19TransportSymbol, LeanDirac.c19Character,
    LeanDirac.normSq_one_sub_exp_I]
  norm_num [LeanDirac.c19Weight, LeanDirac.c19PhaseAngle, LeanDirac.c19Coord,
    Fin.sum_univ_succ, Real.cos_add, Real.cos_sub, Real.cos_neg]
  ring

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

def affineEquation (x y : ℚ) : ℚ :=
  (x^2+4*x+1)*(y^2+4*y+1)-16*x*y

def quarticCoordinate (x y : ℚ) : ℚ :=
  (x^2+4*x+1)*y+2*(x^2+1)

/-- An exact polynomial identity behind the rational curve map. -/
theorem affine_quartic_identity (x y : ℚ) :
    quarticCoordinate x y ^ 2 - quartic x =
      (x^2+4*x+1)*affineEquation x y := by
  unfold quarticCoordinate quartic affineEquation
  ring

theorem affine_to_quartic (x y : ℚ) (h : affineEquation x y = 0) :
    quarticCoordinate x y ^ 2 = quartic x := by
  have e := affine_quartic_identity x y
  rw [h, mul_zero] at e
  exact sub_eq_zero.mp e

theorem quartic_to_affine (x v : ℚ) (hA : x^2+4*x+1 ≠ 0)
    (hv : v^2 = quartic x) :
    affineEquation x ((v-2*(x^2+1))/(x^2+4*x+1)) = 0 := by
  let y := (v-2*(x^2+1))/(x^2+4*x+1)
  have hcoord : quarticCoordinate x y = v := by
    dsimp [quarticCoordinate,y]
    rw [mul_div_cancel₀ _ hA]
    ring
  have e := affine_quartic_identity x y
  rw [hcoord,hv,sub_self] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hA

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
#print axioms native_symbol_cartesian
#print axioms quartic_factor
#print axioms affine_to_quartic
#print axioms quartic_to_affine
#print axioms fiber_discriminant_factor
#print axioms exceptional_parameter_factor

end LeanLanglandDerivation
