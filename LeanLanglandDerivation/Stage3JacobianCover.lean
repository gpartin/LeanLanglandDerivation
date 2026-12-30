import LeanLanglandDerivation.Stage1Spectrum

/-! Explicit covariants and a rational 2-covering map for the spectral
quartic. The general Jacobian identification uses classical invariant theory. -/
namespace LeanLanglandDerivation

def quarticHessian (x : ℚ) : ℚ :=
  16*(27*x^4+56*x^3-26*x^2+56*x+27)

def quarticSextic (x : ℚ) : ℚ :=
  2048*(x^2-1)*(x^4+x^3+6*x^2+x+1)

/-- The covariant syzygy specialized to the lattice-derived quartic.
This is an unconditional rational polynomial identity. -/
theorem quartic_covariant_syzygy (x : ℚ) :
    quarticHessian x ^ 3 - 768*quarticHessian x*(quartic x)^2 +
      1318912*(quartic x)^3 = 27*(quarticSextic x)^2 := by
  unfold quarticHessian quarticSextic quartic
  ring

def coverX (x v : ℚ) : ℚ := 3*quarticHessian x/(4*v^2)
def coverY (x v : ℚ) : ℚ := 27*quarticSextic x/(8*v^3)

def jacobianEquation (X Y : ℚ) : Prop :=
  Y^2 = X^3-432*X+556416

/-- The explicit covariant map sends each affine quartic point with v≠0
to the candidate Jacobian equation. This does not identify the two curves. -/
theorem quartic_cover_lands_on_jacobian (x v : ℚ)
    (hv : v^2 = quartic x) (hv0 : v ≠ 0) :
    jacobianEquation (coverX x v) (coverY x v) := by
  have hs := quartic_covariant_syzygy x
  rw [← hv] at hs
  unfold jacobianEquation coverX coverY
  field_simp [hv0]
  linear_combination (-1728:ℚ) * hs

def minimalEquation (u w : ℚ) : Prop :=
  w^2+u*w+w=u^3+u^2

theorem minimal_short_identity (u w : ℚ) :
    (864*(2*w+u+1))^2 -
      ((144*u+60)^3-432*(144*u+60)+556416) =
      2985984*(w^2+u*w+w-u^3-u^2) := by ring

theorem minimal_iff_short (u w : ℚ) :
    minimalEquation u w ↔
      jacobianEquation (144*u+60) (864*(2*w+u+1)) := by
  have e := minimal_short_identity u w
  unfold minimalEquation jacobianEquation
  constructor <;> intro h <;> nlinarith [e]

def inverseU (X : ℚ) : ℚ := (X-60)/144
def inverseW (X Y : ℚ) : ℚ := (Y/864-inverseU X-1)/2

theorem minimal_short_inverse (u w : ℚ) :
    inverseU (144*u+60) = u ∧
      inverseW (144*u+60) (864*(2*w+u+1)) = w := by
  constructor <;> dsimp [inverseU,inverseW] <;> ring

/-- Arithmetic of the small integral model: c4=1 and discriminant=-15. -/
theorem minimal_model_invariants :
    (5^2-24*1 : ℤ) = 1 ∧
      (-(5:ℤ)^2*1-8*1^3-27*1^2+9*5*1*1) = -15 := by
  norm_num

theorem short_model_j :
    ((1728:ℚ)*4*(-432)^3)/(4*(-432)^3+27*556416^2) = -1/15 := by
  norm_num

/-- Explicit change from the small integral Weierstrass equation to the
short Jacobian equation; this is not an isomorphism from the torsor itself. -/
theorem minimal_model_to_short (u w : ℚ) (h : minimalEquation u w) :
    jacobianEquation (144*u+60) (864*(2*w+u+1)) := by
  unfold minimalEquation at h
  unfold jacobianEquation
  linear_combination (2985984:ℚ) * h

#print axioms quartic_covariant_syzygy
#print axioms quartic_cover_lands_on_jacobian
#print axioms minimal_model_to_short
#print axioms minimal_iff_short
#print axioms minimal_model_invariants

end LeanLanglandDerivation
