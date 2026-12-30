import LeanLanglandDerivation.Stage15PhaseControl

/-! Exact normal-layer coefficients of the native 19-point stencil after
pairing opposite in-plane Fourier offsets. No surface mode is assumed. -/

namespace LeanLanglandDerivation

private def pairedPlanarFactor (cx cy : ℝ) (d : LeanDirac.C19Neighbor) : ℝ :=
  (if LeanDirac.c19Coord 0 d = 0 then 1 else cx) *
    (if LeanDirac.c19Coord 1 d = 0 then 1 else cy)

def normalPlusCoefficient (cx cy : ℝ) : ℝ :=
  ∑ d : LeanDirac.C19Neighbor,
    if LeanDirac.c19Coord 2 d = 1 then
      LeanDirac.c19Weight d * pairedPlanarFactor cx cy d else 0

def inPlaneCoefficient (cx cy : ℝ) : ℝ :=
  ∑ d : LeanDirac.C19Neighbor,
    if LeanDirac.c19Coord 2 d = 0 then
      LeanDirac.c19Weight d * pairedPlanarFactor cx cy d else 0

def axialDiagonal (cx cy : ℝ) : ℝ := 24 - inPlaneCoefficient cx cy
def axialOffDiagonal (cx cy : ℝ) : ℝ := normalPlusCoefficient cx cy

set_option maxHeartbeats 2000000 in
theorem normal_plus_coefficient (cx cy : ℝ) :
    normalPlusCoefficient cx cy = 2 + 2 * cx + 2 * cy := by
  norm_num [normalPlusCoefficient, pairedPlanarFactor,
    LeanDirac.c19Weight, LeanDirac.c19Coord, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2000000 in
theorem in_plane_coefficient (cx cy : ℝ) :
    inPlaneCoefficient cx cy = 4 * (cx + cy) + 4 * cx * cy := by
  norm_num [inPlaneCoefficient, pairedPlanarFactor,
    LeanDirac.c19Weight, LeanDirac.c19Coord, Fin.sum_univ_succ]
  ring

theorem axial_fourier_coefficients (cx cy : ℝ) :
    axialDiagonal cx cy = 24 - 4 * (cx + cy) - 4 * cx * cy ∧
    axialOffDiagonal cx cy = 2 + 2 * cx + 2 * cy := by
  constructor
  · simp [axialDiagonal, in_plane_coefficient]
    ring
  · exact normal_plus_coefficient cx cy

/-- At zero normal momentum, the normal-layer operator reduces to half
the already-verified squared-difference planar symbol. -/
theorem axial_coefficients_recover_planar_symbol (cx cy : ℝ) :
    axialDiagonal cx cy - 2 * axialOffDiagonal cx cy =
      planarSymbol cx cy / 2 := by
  rw [(axial_fourier_coefficients cx cy).1,
    (axial_fourier_coefficients cx cy).2, planar_symbol]
  ring

theorem axial_coefficients_at_origin :
    axialDiagonal 1 1 = 12 ∧ axialOffDiagonal 1 1 = 6 := by
  constructor <;> norm_num [axial_fourier_coefficients]

#print axioms axial_fourier_coefficients
#print axioms axial_coefficients_recover_planar_symbol

end LeanLanglandDerivation
