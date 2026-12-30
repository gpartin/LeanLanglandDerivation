import LeanLanglandDerivation.Stage26LiveCoreDressing

/-! A two-phase component frame for the exact rotating live-core history.
The frame is a symmetry candidate of the unchanged two-field action. -/

namespace LeanLanglandDerivation
open LeanEinstein.V37Substrate LeanEinstein.Stage1.InfiniteDynamics
open scoped ComplexConjugate

def coreChiFrame (a : ℂ) (c : C3) : C3 := ![a * c 0, c 1, c 2]
def corePsiFrame (a b : ℂ) (p : C3) : C3 :=
  ![a * b * p 0, b * p 1, b * p 2]
def coreAreaFrame (a b : ℂ) (w : C3) : C3 :=
  ![a * b * w 0, a * b * w 1, b * w 2]

theorem core_frame_wedge (a b : ℂ) (c p : C3) :
    wedge (coreChiFrame a c) (corePsiFrame a b p) =
      coreAreaFrame a b (wedge c p) := by
  funext j
  fin_cases j <;>
    simp [coreChiFrame, corePsiFrame, coreAreaFrame, wedge] <;> ring

theorem core_chi_frame_density (a : ℂ) (ha : Complex.normSq a = 1)
    (c : C3) : density (coreChiFrame a c) = density c := by
  simp [density, coreChiFrame, Fin.sum_univ_succ,
    Complex.normSq_mul, ha]

theorem core_psi_frame_density (a b : ℂ)
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (p : C3) : density (corePsiFrame a b p) = density p := by
  simp [density, corePsiFrame, Fin.sum_univ_succ,
    Complex.normSq_mul, ha, hb]

/-- The area adjoint in the matter force transforms in the same frame
as the matter field. -/
theorem core_frame_matter_adjoint (a b : ℂ)
    (ha : Complex.normSq a = 1)
    (c w : C3) :
    adj (coreChiFrame a c) (coreAreaFrame a b w) =
      corePsiFrame a b (adj c w) := by
  have ua : star a * a = 1 := by
    rw [mul_comm]
    change a * conj a = 1
    rw [Complex.mul_conj, ha]
    norm_num
  change (starRingEnd ℂ) a * a = 1 at ua
  funext j
  fin_cases j
  · simp [adj, coreChiFrame, coreAreaFrame, corePsiFrame]
    ring
  · simp [adj, coreChiFrame, coreAreaFrame, corePsiFrame]
    linear_combination (b * (starRingEnd ℂ) (c 0) * w 0) * ua
  · simp [adj, coreChiFrame, coreAreaFrame, corePsiFrame]
    linear_combination (b * (starRingEnd ℂ) (c 0) * w 1) * ua

/-- The other area adjoint transforms in the chi frame. -/
theorem core_frame_chi_adjoint (a b : ℂ)
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (p w : C3) :
    adj (corePsiFrame a b p) (coreAreaFrame a b w) =
      coreChiFrame a (adj p w) := by
  have ua : star a * a = 1 := by
    rw [mul_comm]
    change a * conj a = 1
    rw [Complex.mul_conj, ha]
    norm_num
  have ub : star b * b = 1 := by
    rw [mul_comm]
    change b * conj b = 1
    rw [Complex.mul_conj, hb]
    norm_num
  change (starRingEnd ℂ) a * a = 1 at ua
  change (starRingEnd ℂ) b * b = 1 at ub
  funext j
  fin_cases j
  · simp [adj, coreChiFrame, coreAreaFrame, corePsiFrame]
    linear_combination
      (a * (-(starRingEnd ℂ) (p 1) * w 0 -
        (starRingEnd ℂ) (p 2) * w 1)) * ub
  · simp [adj, coreChiFrame, coreAreaFrame, corePsiFrame]
    linear_combination
      ((starRingEnd ℂ) b * b * (starRingEnd ℂ) (p 0) * w 0) * ua +
        ((starRingEnd ℂ) (p 0) * w 0 -
          (starRingEnd ℂ) (p 2) * w 2) * ub
  · simp [adj, coreChiFrame, coreAreaFrame, corePsiFrame]
    linear_combination
      ((starRingEnd ℂ) b * b * (starRingEnd ℂ) (p 0) * w 1) * ua +
        ((starRingEnd ℂ) (p 0) * w 1 +
          (starRingEnd ℂ) (p 1) * w 2) * ub

private theorem core_scalar_lap_const_mul (z : ℂ)
    (f : Stage1Native.SharedAction.CubicSite → ℂ)
    (x : Stage1Native.SharedAction.CubicSite) :
    Stage1Native.scalarC19Laplacian
        Stage1Native.SharedAction.infiniteGeometry
        (fun y => z * f y) x =
      z * Stage1Native.scalarC19Laplacian
        Stage1Native.SharedAction.infiniteGeometry f x := by
  unfold Stage1Native.scalarC19Laplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

set_option maxHeartbeats 2000000 in
theorem core_chi_frame_lap
    (a : ℂ) (f : Stage1Native.SharedAction.CubicSite → C3)
    (x : Stage1Native.SharedAction.CubicSite) :
    lap (fun y => coreChiFrame a (f y)) x = coreChiFrame a (lap f x) := by
  funext j
  fin_cases j
  · change Stage1Native.scalarC19Laplacian Stage1Native.SharedAction.infiniteGeometry
        (fun y => a * f y 0) x =
        a * Stage1Native.scalarC19Laplacian Stage1Native.SharedAction.infiniteGeometry
          (fun y => f y 0) x
    exact core_scalar_lap_const_mul a (fun y => f y 0) x
  · change Stage1Native.scalarC19Laplacian Stage1Native.SharedAction.infiniteGeometry
        (fun y => f y 1) x =
        Stage1Native.scalarC19Laplacian Stage1Native.SharedAction.infiniteGeometry
          (fun y => f y 1) x
    rfl
  · change Stage1Native.scalarC19Laplacian Stage1Native.SharedAction.infiniteGeometry
        (fun y => f y 2) x =
        Stage1Native.scalarC19Laplacian Stage1Native.SharedAction.infiniteGeometry
          (fun y => f y 2) x
    rfl

set_option maxHeartbeats 2000000 in
theorem core_area_frame_lap
    (a b : ℂ) (f : Stage1Native.SharedAction.CubicSite → C3)
    (x : Stage1Native.SharedAction.CubicSite) :
    lap (fun y => coreAreaFrame a b (f y)) x =
      coreAreaFrame a b (lap f x) := by
  funext j
  fin_cases j
  · change Stage1Native.scalarC19Laplacian Stage1Native.SharedAction.infiniteGeometry
        (fun y => a * b * f y 0) x =
        a * b * Stage1Native.scalarC19Laplacian
          Stage1Native.SharedAction.infiniteGeometry (fun y => f y 0) x
    simpa only [mul_assoc] using
      core_scalar_lap_const_mul (a * b) (fun y => f y 0) x
  · change Stage1Native.scalarC19Laplacian Stage1Native.SharedAction.infiniteGeometry
        (fun y => a * b * f y 1) x =
        a * b * Stage1Native.scalarC19Laplacian
          Stage1Native.SharedAction.infiniteGeometry (fun y => f y 1) x
    simpa only [mul_assoc] using
      core_scalar_lap_const_mul (a * b) (fun y => f y 1) x
  · change Stage1Native.scalarC19Laplacian Stage1Native.SharedAction.infiniteGeometry
        (fun y => b * f y 2) x =
        b * Stage1Native.scalarC19Laplacian Stage1Native.SharedAction.infiniteGeometry
          (fun y => f y 2) x
    exact core_scalar_lap_const_mul b (fun y => f y 2) x

def coreFieldFrame (a b : ℂ) (q : Field) : Field :=
  ⟨fun x => corePsiFrame a b (q.psi x),
   fun x => coreChiFrame a (q.chi x)⟩

theorem core_frame_area_lap (a b : ℂ) (q : Field) (x :
    Stage1Native.SharedAction.CubicSite) :
    areaLap (coreFieldFrame a b q) x =
      coreAreaFrame a b (areaLap q x) := by
  change lap (fun y => wedge (coreChiFrame a (q.chi y))
      (corePsiFrame a b (q.psi y))) x = _
  simp_rw [core_frame_wedge]
  exact core_area_frame_lap a b (W q) x

/-- The complete action-derived matter gradient is equivariant under the
two-phase frame on an arbitrary spatial field, not just on the core. -/
theorem core_frame_matter_gradient (a b : ℂ)
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (q : Field) (x : Stage1Native.SharedAction.CubicSite) :
    gradP (coreFieldFrame a b q) x =
      corePsiFrame a b (gradP q x) := by
  change matterGradient (corePsiFrame a b (q.psi x))
    (coreChiFrame a (q.chi x)) (areaLap (coreFieldFrame a b q) x) = _
  rw [core_frame_area_lap]
  unfold matterGradient gradP
  rw [core_chi_frame_density a ha,
    core_psi_frame_density a b ha hb,
    core_frame_matter_adjoint a b ha]
  funext j
  fin_cases j <;>
    simp [Stage1Native.c3Add, Stage1Native.c3ScaleReal,
      corePsiFrame] <;> ring

/-- The complete chi gradient includes the native spring and area
backreaction and transforms in the chi frame. -/
theorem core_frame_chi_gradient (a b : ℂ)
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (q : Field) (x : Stage1Native.SharedAction.CubicSite) :
    gradC (coreFieldFrame a b q) x =
      coreChiFrame a (gradC q x) := by
  change regulatorGradient (corePsiFrame a b (q.psi x))
    (coreChiFrame a (q.chi x)) (areaLap (coreFieldFrame a b q) x)
    (lap (fun y => coreChiFrame a (q.chi y)) x) = _
  rw [core_frame_area_lap, core_chi_frame_lap]
  unfold regulatorGradient gradC
  rw [core_chi_frame_density a ha,
    core_psi_frame_density a b ha hb,
    core_frame_chi_adjoint a b ha hb]
  funext j
  fin_cases j <;>
    simp [Stage1Native.c3Add, Stage1Native.c3ScaleReal,
      coreChiFrame]; ring

/-- The complete native two-layer update commutes with the rotating-core
component frame for any two input layers and every lattice site. -/
theorem core_frame_native_next (a b : ℂ)
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (h : ℝ) (old now : Field) :
    next h (coreFieldFrame a b old) (coreFieldFrame a b now) =
      coreFieldFrame a b (next h old now) := by
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext x j
    have he := congrFun (core_frame_matter_gradient a b ha hb now x) j
    fin_cases j <;>
      simp [next, coreFieldFrame, advance, corePsiFrame] at he ⊢ <;>
      rw [he] <;> ring
  · funext x j
    have he := congrFun (core_frame_chi_gradient a b ha hb now x) j
    fin_cases j <;>
      simp [next, coreFieldFrame, advance, coreChiFrame] at he ⊢ <;>
      rw [he] <;> ring <;> exact Or.inl trivial

#print axioms core_frame_wedge
#print axioms core_chi_frame_density
#print axioms core_psi_frame_density
#print axioms core_frame_matter_adjoint
#print axioms core_frame_chi_adjoint
#print axioms core_chi_frame_lap
#print axioms core_area_frame_lap
#print axioms core_frame_area_lap
#print axioms core_frame_matter_gradient
#print axioms core_frame_chi_gradient
#print axioms core_frame_native_next

end LeanLanglandDerivation
