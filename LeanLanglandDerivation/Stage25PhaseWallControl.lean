import LeanLanglandDerivation.Stage24TwoCopySurfaceControl
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A common complex phase connects the two opposite occupied vacua.
The phase path uses only the pinned action's existing field components.
The bond cost below is the normal-bond restriction of that action;
the finite-width limiting argument is recorded separately. -/

namespace LeanLanglandDerivation
open LeanEinstein.V37Substrate
noncomputable section

def occupiedPhaseChi (z : ℂ) : C3 :=
  fun j => if j = 2 then (19 / 2 : ℂ) * z else 0

def occupiedPhasePsi (z : ℂ) : C3 :=
  fun j => if j = 0 then (513 / 32 : ℂ) * z else 0

theorem occupied_phase_chi_density (z : ℂ) (hz : Complex.normSq z = 1) :
    density (occupiedPhaseChi z) = (19 / 2 : ℝ) ^ 2 := by
  simp [density, occupiedPhaseChi, Fin.sum_univ_succ,
    Complex.normSq_mul, hz]
  norm_num

theorem occupied_phase_psi_density (z : ℂ) (hz : Complex.normSq z = 1) :
    density (occupiedPhasePsi z) = (513 / 32 : ℝ) ^ 2 := by
  simp [density, occupiedPhasePsi, Fin.sum_univ_succ,
    Complex.normSq_mul, hz]
  norm_num

theorem occupied_phase_wedge (z : ℂ) :
    wedge (occupiedPhaseChi z) (occupiedPhasePsi z) =
      fun j => if j = 1 then -(19 / 2 * (513 / 32) : ℂ) * z ^ 2 else 0 := by
  funext j
  fin_cases j <;> simp [wedge, occupiedPhaseChi, occupiedPhasePsi] <;> ring

def phaseRot (theta : ℝ) : ℂ := Complex.exp (Complex.I * (theta : ℂ))

theorem phase_rot_unit (theta : ℝ) : Complex.normSq (phaseRot theta) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  simp [phaseRot, Complex.norm_exp_I_mul_ofReal]

theorem phase_rot_zero : phaseRot 0 = 1 := by simp [phaseRot]

theorem phase_rot_pi : phaseRot Real.pi = -1 := by
  simpa [phaseRot, mul_comm] using Complex.exp_pi_mul_I

/-- The native on-site energy with the already derived co-rotating
matter term, restricted to the occupied phase family. -/
def occupiedPhaseOnsite (z : ℂ) : ℝ :=
  let dc := density (occupiedPhaseChi z)
  let dp := density (occupiedPhasePsi z)
  radialWell dc + dc * dp / 2 + dp ^ 2 / 4 -
    (355585 / 1024) * dp / 2

theorem occupied_phase_onsite_constant (z : ℂ)
    (hz : Complex.normSq z = 1) :
    occupiedPhaseOnsite z = occupiedPhaseOnsite 1 := by
  simp [occupiedPhaseOnsite, occupied_phase_chi_density z hz,
    occupied_phase_psi_density z hz,
    occupied_phase_chi_density 1 (by simp),
    occupied_phase_psi_density 1 (by simp)]

/-- Complex normal-bond energy for the occupied phase sector. The
coefficients 6 and 6/361 are the C19 normal-bond reductions of the
native chi spring and wedge-area term, respectively. -/
def occupiedPhaseNormalBond (z w : ℂ) : ℝ :=
  6 * density (difference (occupiedPhaseChi z) (occupiedPhaseChi w)) +
    (6 / 361) * density
      (difference (wedge (occupiedPhaseChi z) (occupiedPhasePsi z))
        (wedge (occupiedPhaseChi w) (occupiedPhasePsi w)))

theorem occupied_phase_bond_sign_step :
    occupiedPhaseNormalBond (-1) 1 = 2166 := by
  norm_num [occupiedPhaseNormalBond, occupiedPhaseChi,
    occupiedPhasePsi, density, difference, wedge, Fin.sum_univ_succ,
    Complex.normSq_apply]

theorem occupied_phase_bond_closed_form (z w : ℂ) :
    occupiedPhaseNormalBond z w =
      6 * (19 / 2 : ℝ) ^ 2 * Complex.normSq (w - z) +
        (6 / 361) * ((19 / 2 : ℝ) * (513 / 32)) ^ 2 *
          Complex.normSq (w ^ 2 - z ^ 2) := by
  simp [occupiedPhaseNormalBond, occupiedPhaseChi, occupiedPhasePsi,
    density, difference, wedge, Fin.sum_univ_succ,
    ← mul_sub, ← sub_mul, Complex.normSq_mul]
  have hw : -((19 / 2 : ℂ) * w * ((513 / 32 : ℂ) * w)) +
      (19 / 2 : ℂ) * z * ((513 / 32 : ℂ) * z) =
        -((19 / 2 : ℂ) * (513 / 32 : ℂ)) * (w ^ 2 - z ^ 2) := by ring
  rw [hw, Complex.normSq_mul]
  norm_num [Complex.normSq_mul]
  ring

theorem occupied_phase_bond_rotation_invariant (z q : ℂ)
    (hz : Complex.normSq z = 1) :
    occupiedPhaseNormalBond z (z * q) =
      occupiedPhaseNormalBond 1 q := by
  rw [occupied_phase_bond_closed_form,
    occupied_phase_bond_closed_form]
  have h1 : Complex.normSq (z * q - z) =
      Complex.normSq (q - 1) := by
    have he : z * q - z = z * (q - 1) := by ring
    rw [he, Complex.normSq_mul, hz, one_mul]
  have h2 : Complex.normSq ((z * q) ^ 2 - z ^ 2) =
      Complex.normSq (q ^ 2 - 1) := by
    have he : (z * q) ^ 2 - z ^ 2 = z ^ 2 * (q ^ 2 - 1) := by ring
    rw [he, Complex.normSq_mul, map_pow, hz]
    simp
  rw [h1, h2]
  simp

theorem phase_rot_add (a b : ℝ) :
    phaseRot (a + b) = phaseRot a * phaseRot b := by
  simp [phaseRot, Complex.exp_add, mul_add]

def phaseWallSite (n j : ℕ) : ℂ :=
  phaseRot (Real.pi * (j : ℝ) / (n : ℝ))

theorem phase_wall_site_step (n j : ℕ) :
    phaseWallSite n (j + 1) =
      phaseWallSite n j * phaseRot (Real.pi / (n : ℝ)) := by
  have hangle : Real.pi * ((j + 1 : ℕ) : ℝ) / (n : ℝ) =
      Real.pi * (j : ℝ) / (n : ℝ) + Real.pi / (n : ℝ) := by
    push_cast
    ring
  rw [phaseWallSite, hangle, phase_rot_add]
  rfl

theorem phase_wall_site_unit (n j : ℕ) :
    Complex.normSq (phaseWallSite n j) = 1 :=
  phase_rot_unit _

theorem phase_wall_site_zero (n : ℕ) : phaseWallSite n 0 = 1 := by
  simp [phaseWallSite, phase_rot_zero]

theorem phase_wall_site_endpoint (n : ℕ) (hn : 0 < n) :
    phaseWallSite n n = -1 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [phaseWallSite, mul_div_cancel_right₀ _ hn0, phase_rot_pi]

/-- The energy of an `n`-bond equal-step phase rotation. It is the
closed-form normal-bond cost multiplied by the number of bonds. -/
def equalStepPhaseWallEnergy (n : ℕ) : ℝ :=
  n * occupiedPhaseNormalBond 1
    (phaseRot (Real.pi / n))

theorem equal_step_energy_is_bond_sum (n : ℕ) :
    (∑ j ∈ Finset.range n,
      occupiedPhaseNormalBond (phaseWallSite n j)
        (phaseWallSite n (j + 1))) = equalStepPhaseWallEnergy n := by
  have hstep (j : ℕ) :
      occupiedPhaseNormalBond (phaseWallSite n j)
        (phaseWallSite n (j + 1)) =
          occupiedPhaseNormalBond 1 (phaseRot (Real.pi / (n : ℝ))) := by
    rw [phase_wall_site_step]
    exact occupied_phase_bond_rotation_invariant _ _ (phase_wall_site_unit n j)
  simp_rw [hstep]
  simp [equalStepPhaseWallEnergy]

theorem phase_step_cost_bound (delta : ℝ) :
    occupiedPhaseNormalBond 1 (phaseRot delta) ≤
      (6 * (19 / 2 : ℝ) ^ 2 +
        24 / 361 * ((19 / 2 : ℝ) * (513 / 32)) ^ 2) * delta ^ 2 := by
  rw [occupied_phase_bond_closed_form]
  have hphase := Real.norm_exp_I_mul_ofReal_sub_one_le (x := delta)
  have hphase2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * delta)
  have h1 : Complex.normSq (phaseRot delta - 1) ≤ delta ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    simpa [phaseRot, Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).2 hphase
  have h2 : Complex.normSq ((phaseRot delta) ^ 2 - 1) ≤
      (2 * delta) ^ 2 := by
    rw [show (phaseRot delta) ^ 2 = phaseRot (2 * delta) by
      simp [phaseRot, ← Complex.exp_nat_mul]
      ring]
    rw [Complex.normSq_eq_norm_sq]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).2 hphase2
    have hs : ‖Complex.exp (Complex.I * ((2 * delta : ℝ) : ℂ)) - 1‖ ^ 2 ≤
        (2 * |delta|) ^ 2 := by
      simpa [Real.norm_eq_abs, abs_mul] using hsq
    dsimp [phaseRot]
    nlinarith [sq_abs delta]
  simp only [one_pow] at *
  nlinarith

/-- The explicit equal-step phase-wall bond energy has an `O(1/n)`
upper bound. This is the central energetic obstruction for a protected
opposite-sign wall in the full complex field space. -/
theorem equal_step_phase_wall_energy_bound (n : ℕ) (hn : 0 < n) :
    equalStepPhaseWallEnergy n ≤
      (6 * (19 / 2 : ℝ) ^ 2 +
        24 / 361 * ((19 / 2 : ℝ) * (513 / 32)) ^ 2) *
          Real.pi ^ 2 / (n : ℝ) := by
  have h := phase_step_cost_bound (Real.pi / (n : ℝ))
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  unfold equalStepPhaseWallEnergy
  calc
    _ ≤ (n : ℝ) * ((6 * (19 / 2 : ℝ) ^ 2 +
        24 / 361 * ((19 / 2 : ℝ) * (513 / 32)) ^ 2) *
          (Real.pi / (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- Opposite occupied endpoints can be joined by an equal-step common
phase rotation whose total normal-bond cost is smaller than any
positive threshold. The on-site densities and wedge density remain
at their occupied-vacuum values along this path. -/
theorem equal_step_phase_wall_energy_arbitrarily_small
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ n : ℕ, 0 < n ∧ equalStepPhaseWallEnergy n < epsilon := by
  let C : ℝ := 6 * (19 / 2 : ℝ) ^ 2 +
    24 / 361 * ((19 / 2 : ℝ) * (513 / 32)) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hnum : 0 < C * Real.pi ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (C * Real.pi ^ 2 / epsilon)
  have hnreal : (0 : ℝ) < n := (div_pos hnum hepsilon).trans hn
  have hn0 : 0 < n := by exact_mod_cast hnreal
  refine ⟨n, hn0, ?_⟩
  have hbound : equalStepPhaseWallEnergy n ≤
      C * Real.pi ^ 2 / (n : ℝ) := by
    simpa only [C] using equal_step_phase_wall_energy_bound n hn0
  have hsmall : C * Real.pi ^ 2 / (n : ℝ) < epsilon := by
    apply (div_lt_iff₀ hnreal).2
    have h := (div_lt_iff₀ hepsilon).1 hn
    nlinarith
  exact lt_of_le_of_lt hbound hsmall

theorem opposite_sign_step_is_not_full_phase_minimum :
    ∃ n : ℕ, 0 < n ∧
      equalStepPhaseWallEnergy n < occupiedPhaseNormalBond (-1) 1 := by
  simpa [occupied_phase_bond_sign_step] using
    equal_step_phase_wall_energy_arbitrarily_small 2166 (by norm_num)

#print axioms occupied_phase_chi_density
#print axioms occupied_phase_psi_density
#print axioms occupied_phase_wedge
#print axioms phase_rot_unit
#print axioms phase_rot_pi
#print axioms occupied_phase_onsite_constant
#print axioms occupied_phase_bond_sign_step
#print axioms occupied_phase_bond_closed_form
#print axioms occupied_phase_bond_rotation_invariant
#print axioms phase_wall_site_endpoint
#print axioms equal_step_energy_is_bond_sum
#print axioms phase_step_cost_bound
#print axioms equal_step_phase_wall_energy_bound
#print axioms equal_step_phase_wall_energy_arbitrarily_small
#print axioms opposite_sign_step_is_not_full_phase_minimum
end
end LeanLanglandDerivation
