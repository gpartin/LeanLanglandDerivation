import LeanLanglandDerivation.Stage18HeckeCoveringTest
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! A control for the divisor-clock arithmetic investigated in
LeanCubicalZetaDerivation. Its ideal phase can be prepared on a native
occupied clock, but selecting a divisor, detecting return, and composing
readouts are additional operations. None is asserted to be a symmetry of
the pinned C19 action. -/

namespace LeanLanglandDerivation

noncomputable section

/-- Ideal phase after `n` counts for a clock prepared with period `d`. -/
def divisorClockPhase (d n : ℕ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (d : ℂ)))

theorem divisor_clock_return_iff {d n : ℕ} (hd : d ≠ 0) :
    divisorClockPhase d n = 1 ↔ d ∣ n := by
  rw [divisorClockPhase, Complex.exp_neg, inv_eq_one]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hd

/-- A decoded clock return acting on a signal indexed by integer counts. -/
def divisorReadout (d : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n => if d ∣ n then f n else 0

theorem divisor_readout_eq_clock_return {d : ℕ} (hd : d ≠ 0)
    (f : ℕ → ℂ) (n : ℕ) :
    divisorReadout d f n =
      if divisorClockPhase d n = 1 then f n else 0 := by
  simp only [divisorReadout, divisor_clock_return_iff hd]

/-- Cascaded divisor tests intersect their return sets. -/
theorem divisor_readout_composition (m d : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    divisorReadout m (divisorReadout d f) n =
      if m ∣ n ∧ d ∣ n then f n else 0 := by
  by_cases hm : m ∣ n <;> by_cases hd : d ∣ n <;>
    simp [divisorReadout, hm, hd]

/-- Coprime clock periods give multiplicative return filtering. This is
ordinary divisibility, not the Hecke prime-square law. -/
theorem divisor_readout_coprime_product (m d : ℕ) (h : m.Coprime d)
    (f : ℕ → ℂ) :
    divisorReadout m (divisorReadout d f) = divisorReadout (m * d) f := by
  funext n
  have hiff : m * d ∣ n ↔ m ∣ n ∧ d ∣ n := by
    constructor
    · intro hprod
      exact ⟨(dvd_mul_right m d).trans hprod,
        (dvd_mul_left d m).trans hprod⟩
    · rintro ⟨hm, hd⟩
      exact h.mul_dvd_of_dvd_of_dvd hm hd
  rw [divisor_readout_composition]
  simp only [divisorReadout, hiff]

/-- The return filter is idempotent, unlike a weight-two Hecke operator. -/
theorem divisor_readout_idempotent (d : ℕ) (f : ℕ → ℂ) :
    divisorReadout d (divisorReadout d f) = divisorReadout d f := by
  funext n
  by_cases hd : d ∣ n <;> simp [divisorReadout, hd]

/-- Already at the prime two, the clock-return operator fails the
weight-two prime-square correction on the constant signal. -/
theorem divisor_readout_no_hecke_square :
    divisorReadout 2 (divisorReadout 2 (fun _ => (1 : ℂ))) 2 ≠
      divisorReadout 4 (fun _ => (1 : ℂ)) 2 + 2 := by
  norm_num [divisorReadout]

#print axioms divisor_clock_return_iff
#print axioms divisor_readout_composition
#print axioms divisor_readout_coprime_product
#print axioms divisor_readout_idempotent
#print axioms divisor_readout_no_hecke_square

end

end LeanLanglandDerivation
