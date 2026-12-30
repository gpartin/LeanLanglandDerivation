import LeanLanglandDerivation.Stage22TwoStepChiResponse

/-! Control for using repeated full spin turns as prime operators. The
native spin theorem itself is in LeanDirac/LorentzSpin.lean: its `2π`
rotation negates every cubical component, and its `4π` rotation restores
it. This module formalizes the algebraic consequence of those verified
endpoints; it does not import the external Dirac theorem or identify a
spin turn with a Hecke operator. -/

namespace LeanLanglandDerivation

/-- Pointwise action of `n` repeated full turns on an eight-component
cubical amplitude, according to the independently proved spin-return law. -/
def repeatedSpinTurn (n : ℕ) (z : Fin 8 → ℂ) : Fin 8 → ℂ :=
  fun c => (-1 : ℂ) ^ n * z c

theorem spin_turn_even (n : ℕ) (z : Fin 8 → ℂ) :
    repeatedSpinTurn (2 * n) z = z := by
  funext c
  simp [repeatedSpinTurn, pow_mul]

theorem spin_turn_odd (n : ℕ) (z : Fin 8 → ℂ) :
    repeatedSpinTurn (2 * n + 1) z = fun c => -z c := by
  funext c
  simp [repeatedSpinTurn, pow_add, pow_mul]

/-- The same cubical spin operation is obtained at two distinct odd
prime indices. The indices here are a test assignment, not native labels. -/
theorem spin_turn_seven_equals_eleven (z : Fin 8 → ℂ) :
    repeatedSpinTurn 7 z = repeatedSpinTurn 11 z := by
  funext c
  norm_num [repeatedSpinTurn]

def spinBasis : Fin 8 → ℂ := fun c => if c = 0 then 1 else 0

/-- Directly assigning `T_n` to `n` repeated spin turns fails the
weight-two good-prime square rule already at `p=2`, on a nonzero state. -/
theorem spin_turn_assignment_fails_hecke_square_two :
    repeatedSpinTurn 2 (repeatedSpinTurn 2 spinBasis) ≠
      (fun c => repeatedSpinTurn 4 spinBasis c + 2 * spinBasis c) := by
  intro h
  have hc := congrFun h 0
  norm_num [repeatedSpinTurn, spinBasis] at hc

/-- A possible spin sign for each prepared planar index-two cover. -/
def coverSpinSign (b : Bool) : ℂ := if b then 1 else -1

/-- Even allowing an independently chosen spin sign on each of the three
index-two planar covers, their weighted transfer does not commute with
the exact level-40 transport. This only tests signs, not a derived
spinor/cover coupling or arbitrary complex coefficients. -/
theorem spin_signed_three_covers_not_transport_symmetry
    (a b c : Bool) :
    coveringTransferTwoWeighted (coverSpinSign a) (coverSpinSign b)
        (coverSpinSign c) (transportMultiplier (fun _ _ => 1))
        Complex.I Complex.I ≠
      transportMultiplier
        (coveringTransferTwoWeighted (coverSpinSign a) (coverSpinSign b)
          (coverSpinSign c) (fun _ _ => 1)) Complex.I Complex.I := by
  intro heq
  have h := covering_transfer_commutator_at_quarter
    (coverSpinSign a) (coverSpinSign b) (coverSpinSign c)
  rw [heq] at h
  cases a <;> cases b <;> cases c <;> norm_num [coverSpinSign] at h

#print axioms spin_turn_even
#print axioms spin_turn_odd
#print axioms spin_turn_seven_equals_eleven
#print axioms spin_turn_assignment_fails_hecke_square_two
#print axioms spin_signed_three_covers_not_transport_symmetry

end LeanLanglandDerivation
