import LeanLanglandDerivation.Stage29SpinRouteScreen

/-! A direct two-prime obstruction for reusing one fixed inverse spin route.
The arithmetic traces are computed from the small Jacobian, while the
spin power rule is a candidate construction, not a native theorem. -/

namespace LeanLanglandDerivation

def smallCurveSevenAffine : Finset (ZMod 7 × ZMod 7) :=
  Finset.univ.filter fun uw =>
    uw.2 ^ 2 + uw.1 * uw.2 + uw.2 = uw.1 ^ 3 + uw.1 ^ 2

theorem small_curve_seven_affine_count : smallCurveSevenAffine.card = 7 := by
  decide

theorem small_curve_seven_trace :
    (7 : ℤ) + 1 - ((smallCurveSevenAffine.card : ℤ) + 1) = 0 := by
  rw [small_curve_seven_affine_count]
  norm_num

/-- No nonzero complex route multiplier `z` can give both arithmetic
traces through the unmodified power rule `T_p=z^p+z^(-p)`. In particular,
this rules out assigning every prime to repeated powers of a single
action-selected spin rotation, even if its initial angle is arbitrary. -/
theorem fixed_inverse_spin_powers_miss_two_or_seven
    (z : ℂ) (hz : z ≠ 0)
    (h2 : z ^ 2 + z⁻¹ ^ 2 = -1)
    (h7 : z ^ 7 + z⁻¹ ^ 7 = 0) : False := by
  have hp : z ^ 4 + z ^ 2 + 1 = 0 := by
    have e := congrArg (fun w : ℂ => w * z ^ 2) h2
    field_simp [hz] at e
    linear_combination e
  have h6 : z ^ 6 = 1 := by
    have e : z ^ 6 - 1 = (z ^ 2 - 1) * (z ^ 4 + z ^ 2 + 1) := by ring
    rw [hp] at e
    rw [mul_zero] at e
    exact sub_eq_zero.mp e
  have h14 : z ^ 14 = z ^ 2 := by
    calc
      z ^ 14 = (z ^ 6) ^ 2 * z ^ 2 := by ring
      _ = z ^ 2 := by rw [h6]; ring
  have h7poly : z ^ 14 + 1 = 0 := by
    have e := congrArg (fun w : ℂ => w * z ^ 7) h7
    field_simp [hz] at e
    linear_combination e
  rw [h14] at h7poly
  have hz2 : z ^ 2 = -1 := by linear_combination h7poly
  rw [hz2] at hp
  norm_num at hp
  exact hz hp

#print axioms small_curve_seven_trace
#print axioms fixed_inverse_spin_powers_miss_two_or_seven

end LeanLanglandDerivation
