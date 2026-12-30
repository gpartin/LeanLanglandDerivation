import LeanLanglandDerivation.Stage16AxialFourierControl

/-! Exact first and second wedge variations in all three complex field
components. The axial numerical model is a restriction of this tangent. -/

namespace LeanLanglandDerivation

open LeanDirac

def addScaledC3 (base perturb : LeanDirac.C3) (eps : ℂ) : LeanDirac.C3 :=
  fun component => base component + eps * perturb component

/-- The native wedge term is bilinear, so its full variation has a
first-order mixed term and a second-order perturbation wedge. -/
theorem wedge_affine_expansion (chi psi dchi dpsi : LeanDirac.C3)
    (eps : ℂ) :
    LeanDirac.wedge (addScaledC3 chi dchi eps)
        (addScaledC3 psi dpsi eps) =
      fun component => LeanDirac.wedge chi psi component +
        eps * (LeanDirac.wedge dchi psi component +
          LeanDirac.wedge chi dpsi component) +
        eps ^ 2 * LeanDirac.wedge dchi dpsi component := by
  funext component
  fin_cases component <;>
    simp [LeanDirac.wedge, addScaledC3] <;> ring

def occupiedPsiVector (u : ℝ) : LeanDirac.C3 :=
  fun component => if component = 0 then (u : ℂ) else 0

def occupiedChiVector (r : ℝ) : LeanDirac.C3 :=
  fun component => if component = 2 then (r : ℂ) else 0

def occupiedWedgeTangent (r u : ℝ)
    (dchi dpsi : LeanDirac.C3) : LeanDirac.C3 :=
  fun component =>
    LeanDirac.wedge dchi (occupiedPsiVector u) component +
      LeanDirac.wedge (occupiedChiVector r) dpsi component

/-- All three first-order area components. In particular, the two
untracked transverse components contribute to the native bond tangent. -/
theorem occupied_wedge_tangent_components (r u : ℝ)
    (dchi dpsi : LeanDirac.C3) :
    occupiedWedgeTangent r u dchi dpsi =
      fun component =>
        if component = 0 then -(u : ℂ) * dchi 1
        else if component = 1 then
          -(u : ℂ) * dchi 2 - (r : ℂ) * dpsi 0
        else -(r : ℂ) * dpsi 1 := by
  funext component
  fin_cases component <;>
    simp [occupiedWedgeTangent, occupiedPsiVector,
      occupiedChiVector, LeanDirac.wedge] <;> ring

theorem occupied_wedge_expansion (r u : ℝ)
    (dchi dpsi : LeanDirac.C3) (eps : ℂ) :
    LeanDirac.wedge
        (addScaledC3 (occupiedChiVector r) dchi eps)
        (addScaledC3 (occupiedPsiVector u) dpsi eps) =
      fun component =>
        LeanDirac.wedge (occupiedChiVector r) (occupiedPsiVector u) component +
          eps * occupiedWedgeTangent r u dchi dpsi component +
          eps ^ 2 * LeanDirac.wedge dchi dpsi component := by
  simpa only [occupiedWedgeTangent] using
    wedge_affine_expansion (occupiedChiVector r) (occupiedPsiVector u)
      dchi dpsi eps

/-- The full second-order density response has a term pairing the
existing area difference with the quadratic wedge variation. Omitting
this term at a nonuniform interface would give the wrong tangent. -/
theorem complex_normSq_symmetric_second (a b c : ℂ) (eps : ℝ) :
    Complex.normSq (a + (eps : ℂ) * b + ((eps ^ 2 : ℝ) : ℂ) * c) +
      Complex.normSq (a - (eps : ℂ) * b + ((eps ^ 2 : ℝ) : ℂ) * c) -
        2 * Complex.normSq a =
      2 * eps ^ 2 * (Complex.normSq b +
        2 * (a * star c).re) +
        2 * eps ^ 4 * Complex.normSq c := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  have hre : (((eps : ℂ) ^ 2).re) = eps ^ 2 := by
    simp [pow_two, Complex.mul_re]
  have him : (((eps : ℂ) ^ 2).im) = 0 := by
    simp [pow_two, Complex.mul_im]
  rw [hre, him]
  ring

#print axioms wedge_affine_expansion
#print axioms occupied_wedge_tangent_components
#print axioms occupied_wedge_expansion
#print axioms complex_normSq_symmetric_second

end LeanLanglandDerivation
