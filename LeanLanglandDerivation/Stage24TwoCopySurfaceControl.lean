import LeanLanglandDerivation.Stage23SpinReturnControl

/-! Exact C19 spatial-transport control for the *pair* of four-component
Dirac copy amplitudes. This tests an isolated-plane preparation only. The
Dirac copy classification and its free Hamiltonian are proved in the
separate LeanDiracDerivation repository; no action-to-wall-spinor map is
introduced here. -/

namespace LeanLanglandDerivation
open Stage1Native Stage1Native.SharedAction
open LeanEinstein.V37Substrate
noncomputable section

/-- Two independent four-component amplitudes, matching the copy count
in the external Dirac classification. The copy labels are bookkeeping. -/
abbrev TwoCopyAmplitude := Bool → Fin 4 → ℂ

/-- A preparation supported on the lattice plane `z=0`. -/
def isolatedTwoCopyPlane (u : TwoCopyAmplitude)
    (s : CubicSite) : TwoCopyAmplitude :=
  fun copy component => if s 2 = 0 then u copy component else 0

def twoCopyC19Difference
    (f : CubicSite → TwoCopyAmplitude) (s : CubicSite)
    (copy : Bool) (component : Fin 4) : ℂ :=
  scalarC19Laplacian infiniteGeometry
    (fun t => f t copy component) s

/-- Every component of either copy leaks to a neighboring plane under
the exact weighted 19-point difference. No spinor coefficient or fitted
mass is used in this transport calculation. -/
theorem isolated_two_copy_plane_leak (u : TwoCopyAmplitude)
    (copy : Bool) (component : Fin 4) :
    twoCopyC19Difference (isolatedTwoCopyPlane u)
      ![(0 : ℤ), 0, 1] copy component =
        -6 * u copy component := by
  norm_num [twoCopyC19Difference, isolatedTwoCopyPlane,
    scalarC19Laplacian, infiniteGeometry, c19Coord, c19Weight,
    Fin.sum_univ_succ]
  ring

theorem nonzero_copy_cannot_stay_on_single_plane
    (u : TwoCopyAmplitude) (copy : Bool) (component : Fin 4)
    (h : u copy component ≠ 0) :
    twoCopyC19Difference (isolatedTwoCopyPlane u)
      ![(0 : ℤ), 0, 1] copy component ≠ 0 := by
  rw [isolated_two_copy_plane_leak]
  exact mul_ne_zero (by norm_num) h

/-- The occupied axial wall has a transverse chi direction that is
invisible to the wedge at first order. This is one of the channels
omitted by the earlier axial numerical tangent. -/
def transverseChiPerturbation (a : ℂ) : LeanDirac.C3 :=
  fun j => if j = 0 then a else 0

theorem occupied_transverse_chi_wedge_tangent_zero
    (r u : ℝ) (a : ℂ) :
    occupiedWedgeTangent r u (transverseChiPerturbation a)
      (fun _ => 0) = fun _ => 0 := by
  funext j
  fin_cases j <;>
    simp [occupiedWedgeTangent, transverseChiPerturbation,
      occupiedPsiVector, occupiedChiVector, LeanDirac.wedge]

#print axioms isolated_two_copy_plane_leak
#print axioms nonzero_copy_cannot_stay_on_single_plane
#print axioms occupied_transverse_chi_wedge_tangent_zero
end
end LeanLanglandDerivation
