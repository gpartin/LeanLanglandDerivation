import LeanLanglandDerivation.Stage17FullWedgeTangent

/-! Test a natural rank-two index-two covering correspondence on the
native prepared spectral mode. The covering maps are defined independently
of modular coefficients; the action's exact transport symbol tests them. -/

namespace LeanLanglandDerivation

noncomputable section

def torusTransport (x y : ℂ) : ℂ :=
  40 - 16 * (cosineCoordinate x + cosineCoordinate y) -
    8 * cosineCoordinate x * cosineCoordinate y

/-- Ordinary square nearest-neighbor squared-difference symbol control. -/
def nearestTorusTransport (x y : ℂ) : ℂ :=
  8 - 4 * (cosineCoordinate x + cosineCoordinate y)

def TorusFunction := ℂ → ℂ → ℂ

def yEvenCover : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, 2]]
def sumEvenCover : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![1, 2]]
def xEvenCover : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 0], ![0, 1]]

theorem three_covering_determinants :
    yEvenCover.det = 2 ∧ sumEvenCover.det = 2 ∧ xEvenCover.det = 2 := by
  decide

theorem three_covering_matrices_distinct :
    yEvenCover ≠ sumEvenCover ∧ yEvenCover ≠ xEvenCover ∧
      sumEvenCover ≠ xEvenCover := by
  constructor
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    norm_num [yEvenCover, sumEvenCover] at h10
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [yEvenCover, xEvenCover] at h00
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    norm_num [sumEvenCover, xEvenCover] at h10

/-- The three standard determinant-two planar covering pullbacks.
They correspond to parity conditions y even, x+y even, and x even. -/
def coveringTransferTwo (f : TorusFunction) : TorusFunction :=
  fun x y => f x (y ^ 2) + f (x * y) (y ^ 2) + f (x ^ 2) y

def coveringTransferTwoWeighted (a b c : ℂ) (f : TorusFunction) : TorusFunction :=
  fun x y => a * f x (y ^ 2) + b * f (x * y) (y ^ 2) +
    c * f (x ^ 2) y

def transportMultiplier (f : TorusFunction) : TorusFunction :=
  fun x y => torusTransport x y * f x y

/-- Scalar refinement is the obvious torus power pullback. It is a
geometric map, not a fitted Hecke operator. -/
def scalarRefinement (m : ℕ) (f : TorusFunction) : TorusFunction :=
  fun x y => f (x ^ m) (y ^ m)

theorem scalar_refinement_composition (m n : ℕ) (f : TorusFunction) :
    scalarRefinement m (scalarRefinement n f) =
      scalarRefinement (m * n) f := by
  funext x y
  simp [scalarRefinement, pow_mul]

/-- Bare scalar multiplication has multiplicative composition but no
weight-two prime-square correction. Testing the constant state already
rules out T_p² = T_(p²) + p I for this candidate. -/
theorem scalar_refinement_no_hecke_square (p : ℕ) (hp : 0 < p) :
    scalarRefinement p (scalarRefinement p (fun _ _ => (1 : ℂ)))
        Complex.I Complex.I ≠
      scalarRefinement (p * p) (fun _ _ => (1 : ℂ)) Complex.I Complex.I +
        (p : ℂ) := by
  simp only [scalarRefinement]
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hp)
  intro h
  have hzero : (p : ℂ) = 0 := by linear_combination -h
  exact hp0 hzero

theorem quarter_transport_value :
    torusTransport Complex.I Complex.I = 40 := by
  norm_num [torusTransport, cosineCoordinate, Complex.inv_I]

theorem first_covering_transport_value :
    torusTransport Complex.I (Complex.I ^ 2) = 56 := by
  norm_num [torusTransport, cosineCoordinate, Complex.inv_I,
    Complex.I_sq]

theorem middle_covering_transport_value :
    torusTransport (Complex.I * Complex.I) (Complex.I ^ 2) = 64 := by
  norm_num [torusTransport, cosineCoordinate, Complex.inv_I,
    Complex.I_sq]

theorem last_covering_transport_value :
    torusTransport (Complex.I ^ 2) Complex.I = 56 := by
  norm_num [torusTransport, cosineCoordinate, Complex.inv_I,
    Complex.I_sq]

/-- A positive-weight sum over all three distinct index-two coverings
cannot commute with native transport on the quarter-wave mode.
The exact commutator on the constant test function is 16a+24b+16c. -/
theorem covering_transfer_commutator_at_quarter (a b c : ℂ) :
    coveringTransferTwoWeighted a b c (transportMultiplier (fun _ _ => 1))
        Complex.I Complex.I -
      transportMultiplier (coveringTransferTwoWeighted a b c (fun _ _ => 1))
        Complex.I Complex.I = 16 * a + 24 * b + 16 * c := by
  have hfirst : torusTransport Complex.I (-1) = 56 := by
    simpa [Complex.I_sq] using first_covering_transport_value
  have hmiddle : torusTransport (-1) (-1) = 64 := by
    simpa [Complex.I_sq] using middle_covering_transport_value
  have hlast : torusTransport (-1) Complex.I = 56 := by
    simpa [Complex.I_sq] using last_covering_transport_value
  simp [coveringTransferTwoWeighted, transportMultiplier,
    quarter_transport_value, hfirst, hmiddle, hlast,
    Complex.I_sq]
  ring

theorem unweighted_covering_transfer_not_transport_symmetry :
    coveringTransferTwo (transportMultiplier (fun _ _ => 1))
        Complex.I Complex.I ≠
      transportMultiplier (coveringTransferTwo (fun _ _ => 1))
        Complex.I Complex.I := by
  have h := covering_transfer_commutator_at_quarter 1 1 1
  intro heq
  have hleft :
      coveringTransferTwo (transportMultiplier (fun _ _ => 1))
          Complex.I Complex.I =
        coveringTransferTwoWeighted 1 1 1
          (transportMultiplier (fun _ _ => 1)) Complex.I Complex.I := by
    simp [coveringTransferTwo, coveringTransferTwoWeighted]
  have hright :
      transportMultiplier (coveringTransferTwo (fun _ _ => 1))
          Complex.I Complex.I =
        transportMultiplier (coveringTransferTwoWeighted 1 1 1 (fun _ _ => 1))
          Complex.I Complex.I := by
    simp [transportMultiplier, coveringTransferTwo,
      coveringTransferTwoWeighted]
  rw [hleft, hright] at heq
  rw [heq] at h
  norm_num at h

theorem positive_covering_transfer_not_transport_symmetry
    (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    coveringTransferTwoWeighted (a : ℂ) (b : ℂ) (c : ℂ)
        (transportMultiplier (fun _ _ => 1)) Complex.I Complex.I ≠
      transportMultiplier
        (coveringTransferTwoWeighted (a : ℂ) (b : ℂ) (c : ℂ)
          (fun _ _ => 1)) Complex.I Complex.I := by
  intro heq
  have h := covering_transfer_commutator_at_quarter
    (a : ℂ) (b : ℂ) (c : ℂ)
  rw [heq] at h
  have hre := congrArg Complex.re h
  norm_num at hre
  linarith

theorem nearest_quarter_transport_value :
    nearestTorusTransport Complex.I Complex.I = 8 := by
  norm_num [nearestTorusTransport, cosineCoordinate, Complex.inv_I]

theorem nearest_first_covering_transport_value :
    nearestTorusTransport Complex.I (Complex.I ^ 2) = 12 := by
  norm_num [nearestTorusTransport, cosineCoordinate,
    Complex.inv_I, Complex.I_sq]

theorem nearest_middle_covering_transport_value :
    nearestTorusTransport (Complex.I * Complex.I) (Complex.I ^ 2) = 16 := by
  norm_num [nearestTorusTransport, cosineCoordinate,
    Complex.inv_I, Complex.I_sq]

theorem nearest_last_covering_transport_value :
    nearestTorusTransport (Complex.I ^ 2) Complex.I = 12 := by
  norm_num [nearestTorusTransport, cosineCoordinate,
    Complex.inv_I, Complex.I_sq]

def nearestTransportMultiplier (f : TorusFunction) : TorusFunction :=
  fun x y => nearestTorusTransport x y * f x y

/-- The same covering obstruction occurs for the ordinary square
nearest-neighbor stencil, with coefficients 4,8,4 instead of 16,24,16. -/
theorem nearest_covering_commutator_at_quarter (a b c : ℂ) :
    coveringTransferTwoWeighted a b c
        (nearestTransportMultiplier (fun _ _ => 1)) Complex.I Complex.I -
      nearestTransportMultiplier
        (coveringTransferTwoWeighted a b c (fun _ _ => 1))
        Complex.I Complex.I = 4 * a + 8 * b + 4 * c := by
  have hfirst : nearestTorusTransport Complex.I (-1) = 12 := by
    simpa [Complex.I_sq] using nearest_first_covering_transport_value
  have hmiddle : nearestTorusTransport (-1) (-1) = 16 := by
    simpa [Complex.I_sq] using nearest_middle_covering_transport_value
  have hlast : nearestTorusTransport (-1) Complex.I = 12 := by
    simpa [Complex.I_sq] using nearest_last_covering_transport_value
  simp [coveringTransferTwoWeighted, nearestTransportMultiplier,
    nearest_quarter_transport_value, hfirst, hmiddle, hlast,
    Complex.I_sq]
  ring

#print axioms covering_transfer_commutator_at_quarter
#print axioms three_covering_determinants
#print axioms scalar_refinement_composition
#print axioms scalar_refinement_no_hecke_square
#print axioms positive_covering_transfer_not_transport_symmetry
#print axioms nearest_covering_commutator_at_quarter
#print axioms unweighted_covering_transfer_not_transport_symmetry

end
end LeanLanglandDerivation
