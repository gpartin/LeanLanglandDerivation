import LeanLanglandDerivation.Stage33BrightDarkArea

/-! Test whether the native occupied-core area feedback respects the
ordinary complex structure used by the free Dirac readout. The adjoint
of a nonzero background area acts conjugate-linearly on a transverse
matter perturbation, even though the full tangent remains real-linear.
No global Dirac no-go is inferred from this local term alone. -/

namespace LeanLanglandDerivation
open LeanEinstein.V37Substrate LeanEinstein.Stage1.InfiniteDynamics
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

theorem transverse_area_adjoint_conjugate_response (g : ℂ) :
    adj (transversePsi Complex.I 0) (endpointArea g 0) =
      transverseChi (-Complex.I * g) := by
  rw [transverse_psi_area_adjoint]
  simp [transverseChi, Complex.conj_I]

theorem transverse_area_adjoint_real_response (g : ℂ) :
    adj (transversePsi 1 0) (endpointArea g 0) =
      transverseChi g := by
  rw [transverse_psi_area_adjoint]
  simp [transverseChi]

/-- A nonzero background area channel makes this action-derived
transverse-to-chi feedback fail complex linearity. -/
theorem transverse_area_adjoint_not_complex_linear (g : ℂ) (hg : g ≠ 0) :
    adj (transversePsi Complex.I 0) (endpointArea g 0) ≠
      (fun j => Complex.I *
        adj (transversePsi 1 0) (endpointArea g 0) j) := by
  intro he
  rw [transverse_area_adjoint_conjugate_response,
    transverse_area_adjoint_real_response] at he
  have h := congrFun he 1
  simp [transverseChi] at h
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2 : (2 * Complex.I) * g = 0 := by
    linear_combination -h
  exact hg ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hi))

/-- A nonzero real clock rescaling cannot change the preceding local
complex-linearity failure. This is a statement about scalar clock units,
not about every possible chi-dependent mixing of components. -/
theorem clock_rescaling_keeps_area_antilinearity
    (g : ℂ) (hg : g ≠ 0) (clock : ℝ) (hc : clock ≠ 0) :
    (fun j => (clock : ℂ) *
      adj (transversePsi Complex.I 0) (endpointArea g 0) j) ≠
      (fun j => Complex.I * ((clock : ℂ) *
        adj (transversePsi 1 0) (endpointArea g 0) j)) := by
  intro he
  have h := congrFun he 1
  rw [transverse_area_adjoint_conjugate_response,
    transverse_area_adjoint_real_response] at h
  simp [transverseChi] at h
  have hc' : (clock : ℂ) ≠ 0 := by exact_mod_cast hc
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2 : (clock : ℂ) * ((2 * Complex.I) * g) = 0 := by
    linear_combination -h
  exact hg ((mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hc')).resolve_left
    (mul_ne_zero (by norm_num) hi))

/-- Formal doubled coordinates: the first pair is transverse matter,
the second pair records its conjugate. Only the physical subspace below
corresponds to an actual field perturbation. -/
abbrev NambuMatter := (Fin 2 → ℂ) × (Fin 2 → ℂ)

def physicalNambuMatter (f b : ℂ) : NambuMatter :=
  (![f, b], ![conj f, conj b])

/-- The local chi response becomes complex-linear on doubled coordinates.
This is a bookkeeping lift of an action-derived term, not a Dirac map. -/
def nambuAreaChi (g₀ g₂ : ℂ) (z : NambuMatter) : C3 :=
  transverseChi (z.2 0 * g₀ - z.2 1 * g₂)

theorem nambu_area_chi_physical (g₀ g₂ f b : ℂ) :
    nambuAreaChi g₀ g₂ (physicalNambuMatter f b) =
      adj (transversePsi f b) (endpointArea g₀ g₂) := by
  rw [transverse_psi_area_adjoint]
  rfl

theorem nambu_area_chi_add (g₀ g₂ : ℂ) (z w : NambuMatter) :
    nambuAreaChi g₀ g₂ (z + w) =
      (fun j => nambuAreaChi g₀ g₂ z j +
        nambuAreaChi g₀ g₂ w j) := by
  funext j
  fin_cases j <;> simp [nambuAreaChi, transverseChi]
  ring

theorem nambu_area_chi_smul (g₀ g₂ a : ℂ) (z : NambuMatter) :
    nambuAreaChi g₀ g₂ (a • z) =
      (fun j => a * nambuAreaChi g₀ g₂ z j) := by
  funext j
  fin_cases j <;> simp [nambuAreaChi, transverseChi]
  ring

/-- The physical conjugate-paired locus is real-linear, not a complex
subspace of the doubled bookkeeping space. -/
theorem physical_nambu_not_closed_under_I :
    physicalNambuMatter Complex.I 0 ≠
      Complex.I • physicalNambuMatter 1 0 := by
  intro he
  have h := congrFun (congrArg Prod.snd he) 0
  norm_num [physicalNambuMatter, Complex.conj_I] at h
  have hi : Complex.I = 0 := by
    linear_combination (-1 / 2 : ℂ) * h
  exact Complex.I_ne_zero hi

/-- A reversible chi-dependent readout can re-express translations.
Conjugating by that readout alone does not create new dynamics. -/
def readoutConjugatedShift (readout : Field ≃ Field) (n : ℕ)
    (q : Field) : Field :=
  readout.symm (fieldShift (axisShift n) (readout q))

theorem readout_conjugated_shift_composition
    (readout : Field ≃ Field) (m n : ℕ) (q : Field) :
    readoutConjugatedShift readout m
        (readoutConjugatedShift readout n q) =
      readout.symm
        (fieldShift (fun j => axisShift m j + axisShift n j)
          (readout q)) := by
  simp [readoutConjugatedShift, shift_composition]

/-- No reversible change of field coordinates, including a hypothetical
chi-based measuring readout, makes the bare translation labels 2 and 3
obey coprime Hecke multiplication on all fields. This does not exclude
new chi-driven correspondences that are not conjugated translations. -/
theorem readout_conjugated_shift_not_coprime_hecke
    (readout : Field ≃ Field) :
    readoutConjugatedShift readout 2
        (readoutConjugatedShift readout 3
          (readout.symm pointMatter)) ≠
      readoutConjugatedShift readout 6
        (readout.symm pointMatter) := by
  intro he
  have h := congrArg readout he
  apply prime_translation_not_multiplicative
  simpa [readoutConjugatedShift] using h

#print axioms transverse_area_adjoint_not_complex_linear
#print axioms clock_rescaling_keeps_area_antilinearity
#print axioms nambu_area_chi_physical
#print axioms nambu_area_chi_add
#print axioms nambu_area_chi_smul
#print axioms physical_nambu_not_closed_under_I
#print axioms readout_conjugated_shift_composition
#print axioms readout_conjugated_shift_not_coprime_hecke

end LeanLanglandDerivation
