import LeanLanglandDerivation.Stage30SpinPrimePowerTest

/-! Exact local channel algebra for transverse perturbations of the
prepared live core. The background is chi=(c,0,r), psi=(0,p,0).
This does not assert an infinite-lattice tangent eigenmode or a Dirac
embedding; the spatial and spectral gates are tested separately. -/

namespace LeanLanglandDerivation
open LeanEinstein.V37Substrate LeanEinstein.Stage1.InfiniteDynamics
open scoped ComplexConjugate

def transverseChi (u : ℂ) : C3 := ![0, u, 0]
def transversePsi (f b : ℂ) : C3 := ![f, 0, b]
def middleArea (m : ℂ) : C3 := ![0, m, 0]
def endpointArea (g₀ g₂ : ℂ) : C3 := ![g₀, 0, g₂]

/-- The transverse perturbation creates only the middle area channel. -/
theorem transverse_core_wedge_tangent (p c r u f b : ℂ) :
    liveCoreWedgeTangent p c r (transverseChi u) (transversePsi f b) =
      middleArea (c * b - r * f) := by
  rw [live_core_wedge_tangent_components]
  funext j
  fin_cases j <;>
    simp [transverseChi, transversePsi, middleArea]

/-- The native area adjoint sends a middle-channel area response back
to the two transverse matter components. -/
theorem transverse_matter_area_adjoint (c r m : ℂ) :
    adj (liveCoreChi c r) (middleArea m) =
      transversePsi (-conj r * m) (conj c * m) := by
  funext j
  fin_cases j <;>
    simp [adj, liveCoreChi, middleArea, transversePsi]

/-- Varying chi in the middle component against the background area
also stays in the two transverse matter components. -/
theorem transverse_chi_area_adjoint (u g₀ g₂ : ℂ) :
    adj (transverseChi u) (endpointArea g₀ g₂) =
      transversePsi (-conj u * g₀) (conj u * g₂) := by
  funext j
  fin_cases j <;>
    simp [adj, transverseChi, endpointArea, transversePsi]

/-- Varying transverse matter against the background area drives only
the middle chi component. -/
theorem transverse_psi_area_adjoint (f b g₀ g₂ : ℂ) :
    adj (transversePsi f b) (endpointArea g₀ g₂) =
      transverseChi (conj f * g₀ - conj b * g₂) := by
  funext j
  fin_cases j <;>
    simp [adj, transversePsi, endpointArea, transverseChi]

/-- The change in area itself has no direct chi adjoint against the
occupied background matter orientation. -/
theorem occupied_psi_middle_area_adjoint_zero (p m : ℂ) :
    adj (liveCorePsi p) (middleArea m) = (fun _ => 0 : C3) := by
  funext j
  fin_cases j <;>
    simp [adj, liveCorePsi, middleArea]

#print axioms transverse_core_wedge_tangent
#print axioms transverse_matter_area_adjoint
#print axioms transverse_chi_area_adjoint
#print axioms transverse_psi_area_adjoint
#print axioms occupied_psi_middle_area_adjoint_zero

end LeanLanglandDerivation
