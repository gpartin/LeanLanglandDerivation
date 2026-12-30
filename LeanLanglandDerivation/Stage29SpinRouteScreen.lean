import LeanLanglandDerivation.Stage28TranslationHeckeTest

/-! The inverse-route algebra behind the prime-two Hecke correction, and
an exact obstruction to repairing bare planar covers with fixed phases.
The abstract inverse-pair identity is not an action-derived Hecke operator.
The cover obstruction uses the native C19 torus transport symbol. -/

namespace LeanLanglandDerivation

/-- Two inverse linear routes have exactly two cross terms returning to
the identity. A cubical spin rotor and its inverse are an instance of
the hypotheses, as proved in the separate Dirac derivation. -/
theorem inverse_pair_two_returns
    (U V : Module.End ℂ (Fin 8 → ℂ))
    (hUV : U * V = 1) (hVU : V * U = 1) :
    (U + V) * (U + V) = U * U + V * V + (2 : ℂ) • 1 := by
  calc
    (U + V) * (U + V) = U * U + U * V + V * U + V * V := by
      noncomm_ring
    _ = U * U + V * V + (2 : ℂ) • 1 := by
      rw [hUV, hVU]
      simp [two_smul]
      abel

/-- At the physical unit-torus point `(1,-1)`, the first index-two
cover changes native transport by `-48`; the other two do not. -/
theorem cover_commutator_at_one_neg_one (a b c : ℂ) :
    coveringTransferTwoWeighted a b c
        (transportMultiplier (fun _ _ => 1)) 1 (-1) -
      transportMultiplier
        (coveringTransferTwoWeighted a b c (fun _ _ => 1)) 1 (-1) =
      -48 * a := by
  norm_num [coveringTransferTwoWeighted, transportMultiplier,
    torusTransport, cosineCoordinate]
  ring

/-- At `(-1,1)`, the third cover alone changes transport by `-48`. -/
theorem cover_commutator_at_neg_one_one (a b c : ℂ) :
    coveringTransferTwoWeighted a b c
        (transportMultiplier (fun _ _ => 1)) (-1) 1 -
      transportMultiplier
        (coveringTransferTwoWeighted a b c (fun _ _ => 1)) (-1) 1 =
      -48 * c := by
  norm_num [coveringTransferTwoWeighted, transportMultiplier,
    torusTransport, cosineCoordinate]
  ring

/-- No nonzero constant complex weighting of the three bare index-two
cover branches commutes with the exact native transport multiplier on
the full physical unit torus. Three unit-torus points suffice. This
includes arbitrary constant spin phases, not just plus/minus signs. -/
theorem fixed_weight_covers_transport_only_if_zero (a b c : ℂ)
    (h : ∀ x y : ℂ,
      coveringTransferTwoWeighted a b c
          (transportMultiplier (fun _ _ => 1)) x y =
        transportMultiplier
          (coveringTransferTwoWeighted a b c (fun _ _ => 1)) x y) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha := cover_commutator_at_one_neg_one a b c
  rw [h 1 (-1)] at ha
  have hc := cover_commutator_at_neg_one_one a b c
  rw [h (-1) 1] at hc
  have hb := covering_transfer_commutator_at_quarter a b c
  rw [h Complex.I Complex.I] at hb
  rw [sub_self] at ha hc hb
  have ha0 : a = 0 := by linear_combination (1 / 48 : ℂ) * ha
  have hc0 : c = 0 := by linear_combination (1 / 48 : ℂ) * hc
  refine ⟨ha0, ?_, hc0⟩
  rw [ha0, hc0] at hb
  linear_combination (-1 / 24 : ℂ) * hb

private theorem cosine_one : cosineCoordinate 1 = 1 := by
  norm_num [cosineCoordinate]

private noncomputable def selectedWitness : ℂ :=
  ((-2 : ℂ) + Complex.I * ((Real.sqrt 5 : ℝ) : ℂ)) / 3

private theorem selectedWitness_poly :
    3 * selectedWitness ^ 2 + 4 * selectedWitness + 3 = 0 := by
  have hs : (((Real.sqrt 5 : ℝ) : ℂ) ^ 2) = 5 := by
    norm_num [← Complex.ofReal_pow, Real.sq_sqrt]
  unfold selectedWitness
  ring_nf
  rw [Complex.I_sq, hs]
  ring

private theorem selectedWitness_cosine :
    cosineCoordinate selectedWitness = -2 / 3 := by
  have hy0 : selectedWitness ≠ 0 := by
    intro hy
    have h := selectedWitness_poly
    rw [hy] at h
    norm_num at h
  unfold cosineCoordinate
  field_simp [hy0]
  linear_combination selectedWitness_poly

private theorem selectedWitness_double_cosine :
    cosineCoordinate (selectedWitness ^ 2) = -1 / 9 := by
  have hy0 : selectedWitness ≠ 0 := by
    intro hy
    have h := selectedWitness_poly
    rw [hy] at h
    norm_num at h
  have hdouble : cosineCoordinate (selectedWitness ^ 2) =
      2 * cosineCoordinate selectedWitness ^ 2 - 1 := by
    unfold cosineCoordinate
    field_simp [hy0]
    ring
  rw [hdouble, selectedWitness_cosine]
  norm_num

private theorem selectedWitness_unit : Complex.normSq selectedWitness = 1 := by
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  norm_num [selectedWitness, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, hs]

/-- The opposite quarter-wave orientation is also on level 40, but
its middle covering response differs from the first orientation. -/
theorem opposite_quarter_cover_commutator (a b c : ℂ) :
    coveringTransferTwoWeighted a b c
        (transportMultiplier (fun _ _ => 1)) Complex.I (-Complex.I) -
      transportMultiplier
        (coveringTransferTwoWeighted a b c (fun _ _ => 1))
        Complex.I (-Complex.I) =
      16 * a + 8 * b + 16 * c := by
  norm_num [coveringTransferTwoWeighted, transportMultiplier,
    torusTransport, cosineCoordinate, Complex.I_sq, Complex.inv_I]
  ring

/-- A third physical level-40 point has x=1 and y-coordinate cosine
`-2/3`. Its doubled cosine is `-1/9`. These relations are realized by
`y = exp(i arccos(-2/3))` on the unit circle. -/
theorem third_selected_cover_commutator (a b c y : ℂ)
    (hy : cosineCoordinate y = -2 / 3)
    (hy2 : cosineCoordinate (y ^ 2) = -1 / 9) :
    coveringTransferTwoWeighted a b c
        (transportMultiplier (fun _ _ => 1)) 1 y -
      transportMultiplier
        (coveringTransferTwoWeighted a b c (fun _ _ => 1)) 1 y =
      (-40 / 3 : ℂ) * a + (320 / 27 : ℂ) * b := by
  simp [coveringTransferTwoWeighted, transportMultiplier,
    torusTransport, cosine_one, hy, hy2]
  ring

/-- Conditional selected-level version: any fixed complex branch
weights that commute at all level-40 physical points vanish, provided
the displayed third unit-circle witness is supplied. -/
theorem selected_level_fixed_cover_weights_vanish (a b c y : ℂ)
    (hy : cosineCoordinate y = -2 / 3)
    (hy2 : cosineCoordinate (y ^ 2) = -1 / 9)
    (hyunit : Complex.normSq y = 1)
    (h : ∀ x z : ℂ, Complex.normSq x = 1 →
      Complex.normSq z = 1 → torusTransport x z = 40 →
      coveringTransferTwoWeighted a b c
          (transportMultiplier (fun _ _ => 1)) x z =
        transportMultiplier
          (coveringTransferTwoWeighted a b c (fun _ _ => 1)) x z) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hfirst := covering_transfer_commutator_at_quarter a b c
  rw [h Complex.I Complex.I (by norm_num) (by norm_num)
    quarter_transport_value, sub_self] at hfirst
  have hopen := opposite_quarter_cover_commutator a b c
  have hlevelOpp : torusTransport Complex.I (-Complex.I) = 40 := by
    norm_num [torusTransport, cosineCoordinate, Complex.inv_I]
  rw [h Complex.I (-Complex.I) (by norm_num) (by norm_num)
    hlevelOpp, sub_self] at hopen
  have hthird := third_selected_cover_commutator a b c y hy hy2
  have hlevelY : torusTransport 1 y = 40 := by
    simp [torusTransport, cosine_one, hy]
    ring
  rw [h 1 y (by norm_num) hyunit hlevelY, sub_self] at hthird
  have hb0 : b = 0 := by
    linear_combination (1 / 16 : ℂ) * hopen - (1 / 16 : ℂ) * hfirst
  have ha0 : a = 0 := by
    rw [hb0] at hthird
    linear_combination (3 / 40 : ℂ) * hthird
  have hc0 : c = 0 := by
    rw [ha0, hb0] at hfirst
    linear_combination (-1 / 16 : ℂ) * hfirst
  exact ⟨ha0, hb0, hc0⟩

/-- The explicit third witness is on the complex unit circle. Thus the
three-point obstruction applies already on the real-momentum level-40
locus, without requiring commutation on the algebraic extension. -/
theorem selected_level_no_fixed_cover_weights (a b c : ℂ)
    (h : ∀ x z : ℂ, Complex.normSq x = 1 →
      Complex.normSq z = 1 → torusTransport x z = 40 →
      coveringTransferTwoWeighted a b c
          (transportMultiplier (fun _ _ => 1)) x z =
        transportMultiplier
          (coveringTransferTwoWeighted a b c (fun _ _ => 1)) x z) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  selected_level_fixed_cover_weights_vanish a b c selectedWitness
    selectedWitness_cosine selectedWitness_double_cosine
    selectedWitness_unit h

/-- Independent exact point count on the small integral Jacobian model
`w²+uw+w=u³+u²` at the good prime two. The affine count excludes the
single Weierstrass point at infinity. -/
def smallCurveTwoAffine : Finset (ZMod 2 × ZMod 2) :=
  Finset.univ.filter fun uw =>
    uw.2 ^ 2 + uw.1 * uw.2 + uw.2 = uw.1 ^ 3 + uw.1 ^ 2

theorem small_curve_two_affine_count : smallCurveTwoAffine.card = 3 := by
  decide

theorem small_curve_two_trace :
    (2 : ℤ) + 1 - ((smallCurveTwoAffine.card : ℤ) + 1) = -1 := by
  rw [small_curve_two_affine_count]
  norm_num

#print axioms inverse_pair_two_returns
#print axioms fixed_weight_covers_transport_only_if_zero
#print axioms selected_level_fixed_cover_weights_vanish
#print axioms selected_level_no_fixed_cover_weights
#print axioms small_curve_two_trace

end LeanLanglandDerivation
