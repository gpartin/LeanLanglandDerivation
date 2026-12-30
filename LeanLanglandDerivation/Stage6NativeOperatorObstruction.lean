import LeanLanglandDerivation.Stage1Spectrum

/-! Powering Fourier characters is the direct momentum-rescaling candidate.
It does not act within the selected level-40 spectral curve. -/
namespace LeanLanglandDerivation

theorem squared_quarter_wave_level :
    planarSymbol (-1) (-1) = 64 := by
  norm_num [planarSymbol, cosineSymbol]

theorem squared_character_changes_level :
    algebraicLevel (64:ℂ) (Complex.I^2) (Complex.I^2) ∧
      ¬algebraicLevel (40:ℂ) (Complex.I^2) (Complex.I^2) := by
  norm_num [algebraicLevel, Complex.I_sq]

/-- A literal square-power operation on the Fourier torus cannot be an
endomorphism of the chosen level-40 curve: it sends its prepared point to
level 64. This excludes that naive Hecke proposal, not all correspondences. -/
theorem character_square_not_level40_endomorphism :
    ∃ x y : ℂ, algebraicLevel (40:ℂ) x y ∧
      ¬algebraicLevel (40:ℂ) (x^2) (y^2) := by
  exact ⟨Complex.I, Complex.I, quarter_wave_curve,
    squared_character_changes_level.2⟩

#print axioms character_square_not_level40_endomorphism

end LeanLanglandDerivation
