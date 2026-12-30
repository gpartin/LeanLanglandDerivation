import LeanLanglandDerivation.Stage32TransverseParity

/-! The exact first variation of the native area term distinguishes two
transverse matter directions at a prepared occupied core. This is a local
identity, not a claim that either direction is an invariant lattice mode. -/

namespace LeanLanglandDerivation
open LeanEinstein.V37Substrate LeanEinstein.Stage1.InfiniteDynamics
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

/-- This transverse matter direction does not vary the occupied core area. -/
def darkMatter (c r : ℂ) : C3 := transversePsi c r

/-- This transverse matter direction is the adjoint image of a unit
middle-area response. -/
def brightMatter (c r : ℂ) : C3 :=
  transversePsi (-conj r) (conj c)

def transverseAreaFeedback (c r f b : ℂ) : C3 :=
  adj (liveCoreChi c r) (middleArea (c * b - r * f))

theorem dark_matter_area_variation_zero (p c r : ℂ) :
    liveCoreWedgeTangent p c r (transverseChi 0) (darkMatter c r) =
      middleArea 0 := by
  rw [darkMatter, transverse_core_wedge_tangent]
  congr 1
  ring

theorem dark_matter_area_feedback_zero (c r : ℂ) :
    transverseAreaFeedback c r c r = transversePsi 0 0 := by
  unfold transverseAreaFeedback
  rw [show c * r - r * c = 0 by ring]
  rw [transverse_matter_area_adjoint]
  simp

/-- The bright direction has an exact native area response proportional
to its squared core-field norm. No parameter was fitted. -/
theorem bright_matter_area_feedback (c r : ℂ) :
    transverseAreaFeedback c r (-conj r) (conj c) =
      transversePsi
        (-(conj r) * (c * conj c + r * conj r))
        ((conj c) * (c * conj c + r * conj r)) := by
  unfold transverseAreaFeedback
  rw [transverse_matter_area_adjoint]
  congr 1 <;> ring

/-- For a nonzero core-field norm, the bright response cannot vanish,
whereas the dark response is exactly zero. This distinguishes the two
directions in the area contribution to the native tangent. -/
theorem bright_matter_area_feedback_nonzero (c r : ℂ)
    (hn : c * conj c + r * conj r ≠ 0) :
    transverseAreaFeedback c r (-conj r) (conj c) ≠
      transversePsi 0 0 := by
  intro he
  rw [bright_matter_area_feedback] at he
  have hf := congrFun he 0
  have hb := congrFun he 2
  simp only [transversePsi, Matrix.cons_val_zero,
    Matrix.cons_val_two] at hf hb
  have hc : conj c = 0 := (mul_eq_zero.mp hb).resolve_right hn
  have hr : conj r = 0 := neg_eq_zero.mp
    ((mul_eq_zero.mp hf).resolve_right hn)
  have hc0 : c = 0 := by simpa using congrArg conj hc
  have hr0 : r = 0 := by simpa using congrArg conj hr
  simp [hc0, hr0] at hn

theorem parity_commutes_with_translation (v : CubicSite) (q : Field) :
    parityField (fieldShift v q) = fieldShift v (parityField q) := by
  rfl

/-- Decorating a true lattice translation by the exact chi-supported
parity gives another native symmetry. Its prime labels are still just
spatial displacements; no prime correspondence is induced. -/
def parityDecoratedShift (n : ℕ) (q : Field) : Field :=
  parityField (fieldShift (axisShift n) q)

theorem parity_decorated_shift_next (n : ℕ) (h : ℝ)
    (old now : Field) :
    next h (parityDecoratedShift n old) (parityDecoratedShift n now) =
      parityDecoratedShift n (next h old now) := by
  unfold parityDecoratedShift
  rw [parity_native_next, shift_next]

theorem parity_decorated_shift_composition (m n : ℕ) (q : Field) :
    parityDecoratedShift m (parityDecoratedShift n q) =
      fieldShift (fun j => axisShift m j + axisShift n j) q := by
  unfold parityDecoratedShift
  rw [parity_commutes_with_translation, parity_involution,
    shift_composition]

theorem parity_decorated_shift_two_three_not_multiplicative :
    parityDecoratedShift 2 (parityDecoratedShift 3 pointMatter) ≠
      parityDecoratedShift 6 pointMatter := by
  intro heq
  let x : CubicSite := fun j => if j = 0 then -5 else 0
  have h := congrFun (congrFun (congrArg State.psi heq) x) 0
  have hl : siteShift (fun j => axisShift 2 j + axisShift 3 j) x =
      (fun _ => 0 : CubicSite) := by
    funext j
    fin_cases j <;> norm_num [siteShift, axisShift, x]
  have hr : siteShift (axisShift 6) x ≠ (fun _ => 0 : CubicSite) := by
    intro he
    have hj := congrFun he 0
    norm_num [siteShift, axisShift, x] at hj
  rw [parity_decorated_shift_composition] at h
  simp [parityDecoratedShift, fieldShift, parityField, parityPsi,
    pointMatter, hl, hr] at h

#print axioms dark_matter_area_variation_zero
#print axioms dark_matter_area_feedback_zero
#print axioms bright_matter_area_feedback
#print axioms bright_matter_area_feedback_nonzero
#print axioms parity_decorated_shift_next
#print axioms parity_decorated_shift_composition
#print axioms parity_decorated_shift_two_three_not_multiplicative

end LeanLanglandDerivation
