import LeanLanglandDerivation.Stage25PhaseWallControl

/-! Exact local wedge tangent on a live, noncollinear chi core.
The background has chi=(c,0,r) and psi=(0,p,0). This is the orientation
used in the localized rotating-core preparation. These results identify
necessary channels for any cubical spinor map on that background; they do
not assert that a proposed dressing solves the full field equations. -/

namespace LeanLanglandDerivation
open LeanEinstein.V37Substrate
open LeanEinstein.Stage1.InfiniteDynamics

def liveCoreChi (c r : ℂ) : C3 := ![c, 0, r]
def liveCorePsi (p : ℂ) : C3 := ![0, p, 0]

/-- First variation of the exact native exterior product. -/
def liveCoreWedgeTangent (p c r : ℂ) (dchi dpsi : C3) : C3 :=
  fun j => wedge dchi (liveCorePsi p) j +
    wedge (liveCoreChi c r) dpsi j

/-- All three wedge channels, including the axial matter response. -/
theorem live_core_wedge_tangent_components (p c r : ℂ) (dchi dpsi : C3) :
    liveCoreWedgeTangent p c r dchi dpsi =
      ![p * dchi 0 + c * dpsi 1,
        c * dpsi 2 - r * dpsi 0,
        -p * dchi 2 - r * dpsi 1] := by
  funext j
  fin_cases j <;>
    simp [liveCoreWedgeTangent, liveCoreChi, liveCorePsi, wedge] <;> ring

/-- A literal copied input in matter component zero drives the middle
wedge channel regardless of how chi is perturbed at that site. -/
theorem copied_input_middle_wedge (p c r f : ℂ) (dchi : C3) :
    liveCoreWedgeTangent p c r dchi ![f, 0, 0] 1 = -r * f := by
  rw [live_core_wedge_tangent_components]
  simp

/-- Eliminating that channel requires an axial matter component. Chi
response alone cannot supply it. -/
theorem copied_input_requires_axial_matter (p c r f : ℂ)
    (dchi dpsi : C3) (hf : dpsi 0 = f)
    (hzero : liveCoreWedgeTangent p c r dchi dpsi 1 = 0) :
    c * dpsi 2 = r * f := by
  rw [live_core_wedge_tangent_components] at hzero
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hzero
  rw [hf] at hzero
  exact sub_eq_zero.mp hzero

/-- A simple local wedge-preserving dressing, derived by solving all
three linear channels. The free amplitudes s,t,v are not dynamic
solutions or new action coefficients. -/
def dressedCoreChi (c r s v : ℂ) : C3 := ![-c * s, v, -r * s]
def dressedCorePsi (p c r s t : ℂ) : C3 := ![c * t, p * s, r * t]

theorem dressed_core_wedge_tangent_zero (p c r s t v : ℂ) :
    liveCoreWedgeTangent p c r (dressedCoreChi c r s v)
      (dressedCorePsi p c r s t) = fun _ => 0 := by
  rw [live_core_wedge_tangent_components]
  funext j
  fin_cases j <;>
    simp [dressedCoreChi, dressedCorePsi] <;> ring

/-- A matter perturbation parallel to chi preserves the exterior product
exactly, including all powers of its amplitude. -/
theorem parallel_matter_wedge_unchanged (chi psi : C3) (t : ℂ) :
    wedge chi (fun j => psi j + t * chi j) = wedge chi psi := by
  funext j
  fin_cases j <;> simp [wedge] <;> ring

/-- Apply the pointwise parallel matter dressing to a complete native
field, with both spatial profiles allowed to vary. -/
def parallelMatter (q : Field)
    (t : Stage1Native.SharedAction.CubicSite → ℂ) : Field :=
  ⟨fun x j => q.psi x j + t x * q.chi x j, q.chi⟩

/-- Since the native area field is unchanged at every site, its complete
weighted 19-point spatial difference is unchanged too. -/
theorem parallel_matter_area_lap_unchanged (q : Field)
    (t : Stage1Native.SharedAction.CubicSite → ℂ) :
    areaLap (parallelMatter q t) = areaLap q := by
  have hw : W (parallelMatter q t) = W q := by
    funext x
    exact parallel_matter_wedge_unchanged (q.chi x) (q.psi x) (t x)
  exact congrArg lap hw

/-- The local material density of the parallel input on this core has
no first-order cross term with the original transverse matter. -/
theorem parallel_core_matter_density (p c r t : ℂ) :
    density (![t * c, p, t * r] : C3) =
      Complex.normSq p + Complex.normSq (t * c) +
        Complex.normSq (t * r) := by
  simp [density, Fin.sum_univ_succ]
  ring

/-- Complete onsite coefficient seen by the parallel matter input.
The spatial area difference disappears for this preparation. -/
def parallelCoreMatterLoad (p c r t : ℂ) : ℝ :=
  Complex.normSq c + Complex.normSq r + Complex.normSq p +
    Complex.normSq (t * c) + Complex.normSq (t * r)

/-- Even though the wedge and its C19 difference stay fixed, the full
native matter force responds through the onsite density. Component zero
gets a pointwise restoring term rather than the original area transport. -/
theorem parallel_core_matter_gradient_zero (p c r t : ℂ) (g : C3) :
    matterGradient (![t * c, p, t * r] : C3) (liveCoreChi c r) g 0 -
      matterGradient (liveCorePsi p) (liveCoreChi c r) g 0 =
      (parallelCoreMatterLoad p c r t : ℂ) * (t * c) := by
  simp [parallelCoreMatterLoad, matterGradient, Stage1Native.c3Add,
    Stage1Native.c3ScaleReal,
    liveCoreChi, liveCorePsi, density, Fin.sum_univ_succ]
  ring_nf
  simp

theorem parallel_core_matter_gradient_two (p c r t : ℂ) (g : C3) :
    matterGradient (![t * c, p, t * r] : C3) (liveCoreChi c r) g 2 -
      matterGradient (liveCorePsi p) (liveCoreChi c r) g 2 =
      (parallelCoreMatterLoad p c r t : ℂ) * (t * r) := by
  simp [parallelCoreMatterLoad, matterGradient, Stage1Native.c3Add,
    Stage1Native.c3ScaleReal,
    liveCoreChi, liveCorePsi, density, Fin.sum_univ_succ]
  ring_nf
  simp

#print axioms live_core_wedge_tangent_components
#print axioms copied_input_middle_wedge
#print axioms copied_input_requires_axial_matter
#print axioms dressed_core_wedge_tangent_zero
#print axioms parallel_matter_wedge_unchanged
#print axioms parallel_matter_area_lap_unchanged
#print axioms parallel_core_matter_density
#print axioms parallel_core_matter_gradient_zero
#print axioms parallel_core_matter_gradient_two

end LeanLanglandDerivation
