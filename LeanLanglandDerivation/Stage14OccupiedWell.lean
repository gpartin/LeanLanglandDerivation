import LeanLanglandDerivation.Stage13RotatingLayer

/-! The effective on-site energy for the exact occupied rotating ansatz.
Its floor is derived from the unchanged sixth-power well and matter coupling.
No infinite-lattice interface is inferred from this local energy result. -/

namespace LeanLanglandDerivation

noncomputable section

def rotatingFrequencySquared : ℝ := 355585 / 1024

def rotatingEffectiveOnsite (r u : ℝ) : ℝ :=
  (r ^ 2 - 361) ^ 6 / (4 * 19 ^ 8) +
    r ^ 2 * u ^ 2 / 2 + u ^ 4 / 4 -
      rotatingFrequencySquared * u ^ 2 / 2

def rotatingReducedQuartic (s : ℝ) : ℝ :=
  256 * s ^ 4 - 508288 * s ^ 3 + 406601520 * s ^ 2 -
    163343298832 * s + 28073829706773

private theorem rotating_reduced_quartic_shift (s : ℝ) :
    rotatingReducedQuartic s =
      256 * (361 - s) ^ 4 + 138624 * (361 - s) ^ 3 +
        56298672 * (361 - s) ^ 2 +
        20323820592 * (361 - s) + 2530550893109 := by
  unfold rotatingReducedQuartic
  ring

theorem rotating_reduced_quartic_positive (s : ℝ)
    (hs : s ≤ rotatingFrequencySquared) :
    0 < rotatingReducedQuartic s := by
  have hfreq : rotatingFrequencySquared < 361 := by
    norm_num [rotatingFrequencySquared]
  have h : 0 ≤ 361 - s := by linarith
  rw [rotating_reduced_quartic_shift]
  positivity

theorem rotating_reduced_factorization (s : ℝ) :
    (s - 361) ^ 6 / (4 * 19 ^ 8) -
        (rotatingFrequencySquared - s) ^ 2 / 4 -
      ((361 / 4 - 361) ^ 6 / (4 * 19 ^ 8) -
        (rotatingFrequencySquared - 361 / 4) ^ 2 / 4) =
      (4 * s - 361) ^ 2 * rotatingReducedQuartic s /
        278258696863744 := by
  unfold rotatingFrequencySquared rotatingReducedQuartic
  ring

theorem rotating_effective_bulk_value :
    rotatingEffectiveOnsite (19 / 2) (513 / 32) =
      -(44936896257 / 4194304) := by
  norm_num [rotatingEffectiveOnsite, rotatingFrequencySquared]

private theorem rotating_effective_square_completion (r u : ℝ) :
    rotatingEffectiveOnsite r u =
      (r ^ 2 - 361) ^ 6 / (4 * 19 ^ 8) -
        (rotatingFrequencySquared - r ^ 2) ^ 2 / 4 +
        (u ^ 2 - (rotatingFrequencySquared - r ^ 2)) ^ 2 / 4 := by
  unfold rotatingEffectiveOnsite
  ring

/-- The prepared occupied state is a global on-site minimum of the
co-rotating potential. It is not merely a stationary point. -/
theorem rotating_effective_global_floor (r u : ℝ) :
    rotatingEffectiveOnsite (19 / 2) (513 / 32) ≤
      rotatingEffectiveOnsite r u := by
  by_cases hs : r ^ 2 ≤ rotatingFrequencySquared
  · conv_rhs => rw [rotating_effective_square_completion]
    have hfactor := rotating_reduced_factorization (r ^ 2)
    have hq := rotating_reduced_quartic_positive (r ^ 2) hs
    have hsq : 0 ≤ (4 * r ^ 2 - 361) ^ 2 := sq_nonneg _
    have hrest : 0 ≤
        (u ^ 2 - (rotatingFrequencySquared - r ^ 2)) ^ 2 / 4 := by positivity
    have hfactor_nonneg : 0 ≤
        (4 * r ^ 2 - 361) ^ 2 * rotatingReducedQuartic (r ^ 2) /
          278258696863744 := by positivity
    have hbulk :
        rotatingEffectiveOnsite (19 / 2) (513 / 32) =
          (361 / 4 - 361) ^ 6 / (4 * 19 ^ 8) -
            (rotatingFrequencySquared - 361 / 4) ^ 2 / 4 := by
      rw [rotating_effective_bulk_value]
      norm_num [rotatingFrequencySquared]
    rw [hbulk]
    linarith
  · have hs' : rotatingFrequencySquared ≤ r ^ 2 := le_of_not_ge hs
    have hrad : 0 ≤ (r ^ 2 - 361) ^ 6 / (4 * 19 ^ 8) := by positivity
    have hmat : 0 ≤ (r ^ 2 - rotatingFrequencySquared) * u ^ 2 / 2 := by
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg _)) (by norm_num)
    have he : rotatingEffectiveOnsite r u =
        (r ^ 2 - 361) ^ 6 / (4 * 19 ^ 8) +
          (r ^ 2 - rotatingFrequencySquared) * u ^ 2 / 2 +
          u ^ 4 / 4 := by
      unfold rotatingEffectiveOnsite
      ring
    rw [rotating_effective_bulk_value, he]
    have hu : 0 ≤ u ^ 4 / 4 := by positivity
    linarith

theorem rotating_effective_opposite_chi_vacuum :
    rotatingEffectiveOnsite (-(19 / 2)) (513 / 32) =
      rotatingEffectiveOnsite (19 / 2) (513 / 32) := by
  simp [rotatingEffectiveOnsite]

theorem rotating_effective_opposite_phase_vacuum :
    rotatingEffectiveOnsite (-(19 / 2)) (-(513 / 32)) =
      rotatingEffectiveOnsite (19 / 2) (513 / 32) := by
  simp [rotatingEffectiveOnsite]
  ring

/-- Normal bond energy after the paired C19 weights are reduced to one
axis. Its derivatives give the 12*D chi spring and (12/361)*D(ru) terms. -/
def rotatingNormalBondEnergy (r0 u0 r1 u1 : ℝ) : ℝ :=
  6 * (r1 - r0) ^ 2 + (6 / 361) * (r1 * u1 - r0 * u0) ^ 2

theorem rotating_normal_bond_nonnegative (r0 u0 r1 u1 : ℝ) :
    0 ≤ rotatingNormalBondEnergy r0 u0 r1 u1 := by
  unfold rotatingNormalBondEnergy
  positivity

theorem opposite_phase_step_bond_energy :
    rotatingNormalBondEnergy (-(19 / 2)) (-(513 / 32))
      (19 / 2) (513 / 32) = 2166 := by
  norm_num [rotatingNormalBondEnergy]

theorem same_phase_step_bond_extra :
    rotatingNormalBondEnergy (-(19 / 2)) (513 / 32)
      (19 / 2) (513 / 32) =
        2166 + 6 * (513 / 32 : ℝ) ^ 2 := by
  norm_num [rotatingNormalBondEnergy]

#print axioms rotating_reduced_quartic_positive
#print axioms rotating_reduced_factorization
#print axioms rotating_effective_global_floor
#print axioms rotating_effective_opposite_chi_vacuum
#print axioms rotating_effective_opposite_phase_vacuum
#print axioms opposite_phase_step_bond_energy
#print axioms same_phase_step_bond_extra

end
end LeanLanglandDerivation
