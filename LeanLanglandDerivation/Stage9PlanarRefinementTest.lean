import LeanLanglandDerivation.Stage8RefinementControl

/-! The native planar reduction and a prime-three test of momentum
refinement. A zero third momentum is a wave uniform in the third direction,
not a boundary-supported two-dimensional field. -/

namespace LeanLanglandDerivation

/-- Insert a planar momentum into the full C19 momentum space. -/
def planarMomentum (kx ky : ℝ) : LeanDirac.LatticeMomentum := ![kx, ky, 0]

/-- A zero-third-momentum character occupies every layer with the same
phase; it is not confined to one surface. -/
theorem planar_character_uniform_in_third_direction (kx ky : ℝ)
    (s t : LeanDirac.InfiniteCubicSite) (hx : s 0 = t 0) (hy : s 1 = t 1) :
    LeanDirac.cubicLatticeCharacter (planarMomentum kx ky) s =
      LeanDirac.cubicLatticeCharacter (planarMomentum kx ky) t := by
  simp [LeanDirac.cubicLatticeCharacter, LeanDirac.latticePhase,
    planarMomentum, Fin.sum_univ_succ, hx, hy]

/-- The exact three-dimensional weighted stencil restricts to the planar
symbol on modes of zero third momentum. -/
theorem native_planar_restriction (kx ky : ℝ) :
    LeanDirac.c19TransportSymbol (planarMomentum kx ky) =
      planarSymbol (Real.cos kx) (Real.cos ky) := by
  rw [native_symbol_cartesian]
  simp [planarMomentum, planarSymbol, cosineSymbol]
  ring

/-- The weighted C19 neighbor difference underlying the Fourier symbol. -/
def nativeWeightedDifference (f : LeanDirac.InfiniteCubicSite → ℝ)
    (s : LeanDirac.InfiniteCubicSite) : ℝ :=
  ∑ d : LeanDirac.C19Neighbor,
    LeanDirac.c19Weight d * (f s - f (LeanDirac.infiniteC19Neighbor s d))

def planeIndicator (s : LeanDirac.InfiniteCubicSite) : ℝ :=
  if s 2 = 0 then 1 else 0

/-- A field present on one plane has a nonzero native weighted difference
on the adjacent layer. Merely selecting a plane is not an invariant
surface sector for this stencil. -/
theorem isolated_plane_leaks_to_adjacent_layer :
    nativeWeightedDifference planeIndicator ![(0:ℤ), 0, 1] = -6 := by
  norm_num [nativeWeightedDifference, planeIndicator,
    LeanDirac.infiniteC19Neighbor, LeanDirac.c19Coord,
    LeanDirac.c19Weight, Fin.sum_univ_succ]

/-- Triple momentum multiplication sends cosine `c` to this polynomial. -/
def tripleCosine (c : ℚ) : ℚ := 4*c^3-3*c

/-- A physically possible cosine pair on the native planar level 40. -/
theorem rational_cosines_on_level40 :
    (1/2 : ℚ) ≥ -1 ∧ (1/2 : ℚ) ≤ 1 ∧
    (-2/5 : ℚ) ≥ -1 ∧ (-2/5 : ℚ) ≤ 1 ∧
    (40 - 16*((1/2 : ℚ)+(-2/5 : ℚ)) - 8*(1/2 : ℚ)*(-2/5 : ℚ)) = 40 := by
  norm_num

/-- Cubing both Fourier characters moves that very same planar mode away
from level 40. The cosine triple-angle identity is classical; this theorem
checks its consequence in the exact C19 polynomial. -/
theorem triple_refinement_changes_level40 :
    (40 - 16*(tripleCosine (1/2)+tripleCosine (-2/5)) -
      8*tripleCosine (1/2)*tripleCosine (-2/5) : ℚ) =
      40 + 1056/125 := by
  norm_num [tripleCosine]

theorem triple_refinement_not_level40 :
    (40 - 16*(tripleCosine (1/2)+tripleCosine (-2/5)) -
      8*tripleCosine (1/2)*tripleCosine (-2/5) : ℚ) ≠ 40 := by
  rw [triple_refinement_changes_level40]
  norm_num

/-- The algebraic counterexample is an actual real-momentum Fourier mode
of the full C19 stencil, rather than a point only on its complexification. -/
theorem physical_triple_refinement_changes_level :
    ∃ kx ky : ℝ,
      LeanDirac.c19TransportSymbol (planarMomentum kx ky) = 40 ∧
      LeanDirac.c19TransportSymbol (planarMomentum (3*kx) (3*ky)) =
        40 + 1056/125 := by
  refine ⟨Real.arccos (1/2), Real.arccos (-2/5), ?_, ?_⟩
  · rw [native_planar_restriction]
    rw [Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num [planarSymbol, cosineSymbol]
  · rw [native_planar_restriction]
    rw [Real.cos_three_mul, Real.cos_three_mul]
    rw [Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num [planarSymbol, cosineSymbol]

/- A Fourier multiplier is the exact linear transport symbol. Pullback by
triple momentum is the direct planar lattice-refinement candidate. -/
abbrev PlanarCosineField := ℚ → ℚ → ℚ

def planarTransport (f : PlanarCosineField) : PlanarCosineField :=
  fun cx cy => (40 - 16*(cx+cy) - 8*cx*cy)*f cx cy

def triplePullback (f : PlanarCosineField) : PlanarCosineField :=
  fun cx cy => f (tripleCosine cx) (tripleCosine cy)

/-- The direct triple-refinement candidate does not commute with native
linear transport, even on a physically realizable level-40 mode. -/
theorem triple_pullback_not_transport_symmetry :
    planarTransport (triplePullback (fun _ _ => 1)) (1/2) (-2/5) ≠
      triplePullback (planarTransport (fun _ _ => 1)) (1/2) (-2/5) := by
  norm_num [planarTransport, triplePullback, tripleCosine]

#print axioms native_planar_restriction
#print axioms planar_character_uniform_in_third_direction
#print axioms isolated_plane_leaks_to_adjacent_layer
#print axioms triple_refinement_not_level40
#print axioms physical_triple_refinement_changes_level
#print axioms triple_pullback_not_transport_symmetry

end LeanLanglandDerivation
