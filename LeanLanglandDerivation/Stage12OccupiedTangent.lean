import LeanLanglandDerivation.Stage11InterfaceEquations

/-! A local Hessian control at the exact rotating occupied background.
The existing free Dirac theorem uses a zero-psi uniform vacuum, so its
two-channel tangent cannot be silently reused here. -/

namespace LeanLanglandDerivation

open LeanDirac

noncomputable section

def occupiedOnsite (r : ℝ) (z : ℂ) : ℝ :=
  let state : LeanDirac.State PUnit := {
    psi := fun _ component => if component = 0 then z else 0
    chi := fun _ component => if component = 2 then (r : ℂ) else 0 }
  LeanDirac.substrateSitePotential LeanDirac.chi0 state PUnit.unit

theorem occupied_onsite_formula (r : ℝ) (z : ℂ) :
    occupiedOnsite r z =
      LeanDirac.substrateRadialWell LeanDirac.chi0 (r ^ 2) +
        r ^ 2 * Complex.normSq z / 2 +
        Complex.normSq z ^ 2 / 4 := by
  simp [occupiedOnsite, LeanDirac.substrateSitePotential,
    LeanDirac.density, Fin.sum_univ_succ]
  ring

theorem occupied_parallel_second_difference (r a eps : ℝ) :
    occupiedOnsite r ((a + eps : ℝ) : ℂ) +
      occupiedOnsite r ((a - eps : ℝ) : ℂ) -
      2 * occupiedOnsite r (a : ℂ) =
        eps ^ 2 * (r ^ 2 + 3 * a ^ 2) + eps ^ 4 / 2 := by
  simp [occupied_onsite_formula, Complex.normSq_apply]
  ring

theorem occupied_phase_second_difference (r a eps : ℝ) :
    occupiedOnsite r ((a : ℂ) + Complex.I * (eps : ℂ)) +
      occupiedOnsite r ((a : ℂ) - Complex.I * (eps : ℂ)) -
      2 * occupiedOnsite r (a : ℂ) =
        eps ^ 2 * (r ^ 2 + a ^ 2) + eps ^ 4 / 2 := by
  simp [occupied_onsite_formula, Complex.normSq_apply]
  ring

/-- The occupied amplitude and phase quadratures have distinct onsite
quadratic response whenever matter amplitude is nonzero. -/
theorem occupied_quadratures_split (r a eps : ℝ) :
    (occupiedOnsite r ((a + eps : ℝ) : ℂ) +
      occupiedOnsite r ((a - eps : ℝ) : ℂ)) -
    (occupiedOnsite r ((a : ℂ) + Complex.I * (eps : ℂ)) +
      occupiedOnsite r ((a : ℂ) - Complex.I * (eps : ℂ))) =
      2 * a ^ 2 * eps ^ 2 := by
  have hp := occupied_parallel_second_difference r a eps
  have hi := occupied_phase_second_difference r a eps
  linarith

#print axioms occupied_parallel_second_difference
#print axioms occupied_phase_second_difference
#print axioms occupied_quadratures_split

end
end LeanLanglandDerivation
