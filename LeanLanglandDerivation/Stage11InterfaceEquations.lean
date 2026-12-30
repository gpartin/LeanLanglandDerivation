import LeanLanglandDerivation.Stage10SurfaceDiracControl
import C19Core.Extensions.InfiniteDynamics

/-! Exact one-layer reduction of the pinned native field equations.
No background is asserted stationary merely by defining it. -/

namespace LeanLanglandDerivation

open LeanDirac Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics

noncomputable section

def layerScalar (f : ℤ → ℂ) (site : CubicSite) : ℂ := f (site 2)

/-- Six units of C19 weight reach either adjacent layer. -/
theorem native_layer_laplacian (f : ℤ → ℂ) (site : CubicSite) :
    scalarC19Laplacian infiniteGeometry (layerScalar f) site =
      6 * (2 * f (site 2) - f (site 2 + 1) - f (site 2 - 1)) := by
  simp [scalarC19Laplacian, infiniteGeometry, layerScalar,
    LeanEinstein.V37Substrate.c19Weight,
    LeanEinstein.V37Substrate.c19Coord, Fin.sum_univ_succ]
  ring

def chiLayerControl (r : ℤ → ℝ) : Field where
  psi := fun _ _ => 0
  chi := fun site component => if component = 2 then (r (site 2) : ℂ) else 0

private theorem chi_layer_area_zero (r : ℤ → ℝ) (site : CubicSite) :
    W (chiLayerControl r) site = 0 := by
  funext component
  fin_cases component <;>
    simp [W, chiLayerControl, LeanEinstein.V37Substrate.wedge]

private theorem chi_layer_area_lap_zero (r : ℤ → ℝ) (site : CubicSite) :
    areaLap (chiLayerControl r) site = 0 := by
  funext component
  simp [areaLap, lap, scalarC19Laplacian, chi_layer_area_zero]

private theorem chi_layer_density (r : ℤ → ℝ) (site : CubicSite) :
    LeanEinstein.V37Substrate.density ((chiLayerControl r).chi site) =
      r (site 2) ^ 2 := by
  simp [LeanEinstein.V37Substrate.density, chiLayerControl,
    Fin.sum_univ_succ]
  ring

private theorem chi_layer_lap (r : ℤ → ℝ) (site : CubicSite) :
    lap (chiLayerControl r).chi site 2 =
      6 * (2 * (r (site 2) : ℂ) -
        (r (site 2 + 1) : ℂ) - (r (site 2 - 1) : ℂ)) := by
  change scalarC19Laplacian infiniteGeometry
      (layerScalar (fun z => (r z : ℂ))) site = _
  exact native_layer_laplacian (fun z => (r z : ℂ)) site

/-- Zero matter remains a solution of its own static force equation on any
chi-only layer texture. The chi equation still has to be satisfied. -/
theorem chi_layer_matter_gradient_zero (r : ℤ → ℝ) (site : CubicSite) :
    gradP (chiLayerControl r) site = 0 := by
  unfold gradP
  rw [chi_layer_area_lap_zero]
  funext component
  fin_cases component <;>
    simp [matterGradient, chiLayerControl, adj, c3ScaleReal, c3Add]

/-- The exact stationary chi equation for a planar, axial, zero-psi
control background. The coefficient 12 includes both directed copies of
the six-weight normal neighbor sum. -/
theorem chi_layer_gradient (r : ℤ → ℝ) (site : CubicSite) :
    gradC (chiLayerControl r) site 2 =
      ((3 * (r (site 2) ^ 2 - 361) ^ 5 / 19 ^ 8 : ℝ) : ℂ) *
          (r (site 2) : ℂ) +
        12 * (2 * (r (site 2) : ℂ) -
          (r (site 2 + 1) : ℂ) - (r (site 2 - 1) : ℂ)) := by
  unfold gradC
  rw [chi_layer_area_lap_zero]
  simp only [regulatorGradient, c3ScaleReal, c3Add]
  rw [chi_layer_density, chi_layer_lap]
  simp [chiLayerControl, adj, LeanEinstein.V37Substrate.density]
  ring

def occupiedLayerControl (r u : ℤ → ℝ) : Field where
  psi := fun site component => if component = 0 then (u (site 2) : ℂ) else 0
  chi := fun site component => if component = 2 then (r (site 2) : ℂ) else 0

private theorem occupied_layer_psi_density (r u : ℤ → ℝ) (site : CubicSite) :
    LeanEinstein.V37Substrate.density ((occupiedLayerControl r u).psi site) =
      u (site 2) ^ 2 := by
  simp [LeanEinstein.V37Substrate.density, occupiedLayerControl,
    Fin.sum_univ_succ]
  ring

private theorem occupied_layer_chi_density (r u : ℤ → ℝ) (site : CubicSite) :
    LeanEinstein.V37Substrate.density ((occupiedLayerControl r u).chi site) =
      r (site 2) ^ 2 := by
  simp [LeanEinstein.V37Substrate.density, occupiedLayerControl,
    Fin.sum_univ_succ]
  ring

private theorem occupied_layer_area (r u : ℤ → ℝ)
    (site : CubicSite) (component : Fin 3) :
    W (occupiedLayerControl r u) site component =
      if component = 1 then -((r (site 2) * u (site 2) : ℝ) : ℂ) else 0 := by
  fin_cases component <;>
    simp [W, occupiedLayerControl, LeanEinstein.V37Substrate.wedge] <;> ring

private theorem occupied_layer_area_lap (r u : ℤ → ℝ)
    (site : CubicSite) :
    areaLap (occupiedLayerControl r u) site 1 =
      -6 * (2 * ((r (site 2) * u (site 2) : ℝ) : ℂ) -
        ((r (site 2 + 1) * u (site 2 + 1) : ℝ) : ℂ) -
        ((r (site 2 - 1) * u (site 2 - 1) : ℝ) : ℂ)) := by
  have hfun :
      (fun s => W (occupiedLayerControl r u) s 1) =
        layerScalar (fun z => -((r z * u z : ℝ) : ℂ)) := by
    funext s
    simp [occupied_layer_area, layerScalar]
  change scalarC19Laplacian infiniteGeometry
      (fun s => W (occupiedLayerControl r u) s 1) site = _
  rw [hfun, native_layer_laplacian]
  ring

private theorem occupied_layer_chi_lap (r u : ℤ → ℝ) (site : CubicSite) :
    lap (occupiedLayerControl r u).chi site 2 =
      6 * (2 * (r (site 2) : ℂ) -
        (r (site 2 + 1) : ℂ) - (r (site 2 - 1) : ℂ)) := by
  change scalarC19Laplacian infiniteGeometry
      (layerScalar (fun z => (r z : ℂ))) site = _
  exact native_layer_laplacian (fun z => (r z : ℂ)) site

/-- Exact matter force for a planar-uniform, axial chi and real matter
layer profile. This is the spatial half of a possible time-harmonic ansatz,
not a solution until the time equation and chi force close. -/
theorem occupied_layer_matter_gradient (r u : ℤ → ℝ) (site : CubicSite) :
    gradP (occupiedLayerControl r u) site 0 =
      ((r (site 2) ^ 2 + u (site 2) ^ 2 : ℝ) : ℂ) *
          (u (site 2) : ℂ) +
        (12 / 361 : ℂ) * (r (site 2) : ℂ) *
          (2 * ((r (site 2) * u (site 2) : ℝ) : ℂ) -
            ((r (site 2 + 1) * u (site 2 + 1) : ℝ) : ℂ) -
            ((r (site 2 - 1) * u (site 2 - 1) : ℝ) : ℂ)) := by
  unfold gradP
  simp only [matterGradient, c3Add, c3ScaleReal, adj]
  rw [occupied_layer_psi_density, occupied_layer_chi_density,
    occupied_layer_area_lap]
  simp [occupiedLayerControl]
  ring

/-- The simultaneously required chi force. A profile that solves only the
matter equation is not a native background. -/
theorem occupied_layer_chi_gradient (r u : ℤ → ℝ) (site : CubicSite) :
    gradC (occupiedLayerControl r u) site 2 =
      ((u (site 2) ^ 2 +
          3 * (r (site 2) ^ 2 - 361) ^ 5 / 19 ^ 8 : ℝ) : ℂ) *
          (r (site 2) : ℂ) +
        (12 / 361 : ℂ) * (u (site 2) : ℂ) *
          (2 * ((r (site 2) * u (site 2) : ℝ) : ℂ) -
            ((r (site 2 + 1) * u (site 2 + 1) : ℝ) : ℂ) -
            ((r (site 2 - 1) * u (site 2 - 1) : ℝ) : ℂ)) +
        12 * (2 * (r (site 2) : ℂ) -
          (r (site 2 + 1) : ℂ) - (r (site 2 - 1) : ℂ)) := by
  unfold gradC
  simp only [regulatorGradient, c3Add, c3ScaleReal, adj]
  rw [occupied_layer_psi_density, occupied_layer_chi_density,
    occupied_layer_area_lap, occupied_layer_chi_lap]
  simp [occupiedLayerControl]
  ring

/-- An exact occupied homogeneous radius at which the chi force balances
the sixth-power well against matter density. This does not make psi static. -/
theorem homogeneous_occupied_chi_balance (site : CubicSite) :
    gradC (occupiedLayerControl (fun _ => 19 / 2) (fun _ => 513 / 32))
      site 2 = 0 := by
  rw [occupied_layer_chi_gradient]
  norm_num

theorem homogeneous_occupied_psi_force (site : CubicSite) :
    gradP (occupiedLayerControl (fun _ => 19 / 2) (fun _ => 513 / 32))
      site 0 = (355585 / 1024 : ℂ) * (513 / 32 : ℂ) := by
  rw [occupied_layer_matter_gradient]
  norm_num

theorem homogeneous_occupied_psi_not_static (site : CubicSite) :
    gradP (occupiedLayerControl (fun _ => 19 / 2) (fun _ => 513 / 32))
      site 0 ≠ 0 := by
  rw [homogeneous_occupied_psi_force]
  norm_num

def uniformPhaseState (r a : ℝ) (phase : ℂ) : Field where
  psi := fun _ component => if component = 0 then (a : ℂ) * phase else 0
  chi := fun _ component => if component = 2 then (r : ℂ) else 0

private theorem uniform_phase_area_lap_zero (r a : ℝ) (phase : ℂ)
    (site : CubicSite) :
    areaLap (uniformPhaseState r a phase) site = 0 := by
  funext component
  simp [areaLap, lap, scalarC19Laplacian, W, uniformPhaseState]

private theorem uniform_phase_chi_lap_zero (r a : ℝ) (phase : ℂ)
    (site : CubicSite) :
    lap (uniformPhaseState r a phase).chi site = 0 := by
  funext component
  simp [lap, scalarC19Laplacian, uniformPhaseState]

private theorem uniform_phase_psi_density (r a : ℝ) (phase : ℂ)
    (site : CubicSite) :
    LeanEinstein.V37Substrate.density
        ((uniformPhaseState r a phase).psi site) =
      a ^ 2 * Complex.normSq phase := by
  simp [LeanEinstein.V37Substrate.density, uniformPhaseState,
    Fin.sum_univ_succ, Complex.normSq_mul]
  ring
  tauto

private theorem uniform_phase_chi_density (r a : ℝ) (phase : ℂ)
    (site : CubicSite) :
    LeanEinstein.V37Substrate.density
        ((uniformPhaseState r a phase).chi site) = r ^ 2 := by
  simp [LeanEinstein.V37Substrate.density, uniformPhaseState,
    Fin.sum_univ_succ]
  ring

theorem uniform_phase_matter_gradient (r a : ℝ) (phase : ℂ)
    (site : CubicSite) :
    gradP (uniformPhaseState r a phase) site 0 =
      ((r ^ 2 + a ^ 2 * Complex.normSq phase : ℝ) : ℂ) *
        (a : ℂ) * phase := by
  unfold gradP
  rw [uniform_phase_area_lap_zero]
  simp only [matterGradient, c3Add, c3ScaleReal, adj]
  rw [uniform_phase_psi_density, uniform_phase_chi_density]
  simp [uniformPhaseState] <;> try ring <;> tauto

theorem uniform_phase_chi_gradient (r a : ℝ) (phase : ℂ)
    (site : CubicSite) :
    gradC (uniformPhaseState r a phase) site 2 =
      ((a ^ 2 * Complex.normSq phase +
          3 * (r ^ 2 - 361) ^ 5 / 19 ^ 8 : ℝ) : ℂ) * (r : ℂ) := by
  unfold gradC
  rw [uniform_phase_area_lap_zero, uniform_phase_chi_lap_zero]
  simp only [regulatorGradient, c3Add, c3ScaleReal, adj]
  rw [uniform_phase_psi_density, uniform_phase_chi_density]
  simp [uniformPhaseState] <;> try ring <;> tauto

private theorem uniform_phase_other_matter_zero (r a : ℝ) (phase : ℂ)
    (site : CubicSite) (component : Fin 3) (hc : component ≠ 0) :
    gradP (uniformPhaseState r a phase) site component = 0 := by
  unfold gradP
  rw [uniform_phase_area_lap_zero]
  fin_cases component <;>
    simp_all [matterGradient, uniformPhaseState, adj, c3Add, c3ScaleReal]

private theorem uniform_phase_other_chi_zero (r a : ℝ) (phase : ℂ)
    (site : CubicSite) (component : Fin 3) (hc : component ≠ 2) :
    gradC (uniformPhaseState r a phase) site component = 0 := by
  unfold gradC
  rw [uniform_phase_area_lap_zero, uniform_phase_chi_lap_zero]
  fin_cases component <;>
    simp_all [regulatorGradient, uniformPhaseState, adj, c3Add, c3ScaleReal]

theorem occupied_uniform_phase_forces (phase : ℂ)
    (hphase : Complex.normSq phase = 1) (site : CubicSite) :
    gradP (uniformPhaseState (19 / 2) (513 / 32) phase) site =
      (fun component => if component = 0 then
        (355585 / 1024 : ℂ) * (513 / 32 : ℂ) * phase else 0) ∧
    gradC (uniformPhaseState (19 / 2) (513 / 32) phase) site = 0 := by
  constructor
  · funext component
    by_cases hc : component = 0
    · subst component
      rw [uniform_phase_matter_gradient]
      simp [hphase]
      ring
      tauto
    · rw [uniform_phase_other_matter_zero _ _ _ _ _ hc]
      simp [hc]
  · funext component
    by_cases hc : component = 2
    · subst component
      rw [uniform_phase_chi_gradient]
      simp [hphase]
      norm_num
    · exact uniform_phase_other_chi_zero _ _ _ _ _ hc

def occupiedRotationStep : ℝ := Real.sqrt (2048 / 355585)

theorem occupied_rotation_step_frequency :
    (occupiedRotationStep : ℂ) ^ 2 * (355585 / 1024 : ℂ) = 2 := by
  have h : occupiedRotationStep ^ 2 = (2048 / 355585 : ℝ) := by
    unfold occupiedRotationStep
    rw [Real.sq_sqrt (by norm_num)]
  have hc : (occupiedRotationStep : ℂ) ^ 2 =
      (2048 / 355585 : ℂ) := by
    calc
      _ = ((occupiedRotationStep ^ 2 : ℝ) : ℂ) := by norm_cast
      _ = ((2048 / 355585 : ℝ) : ℂ) := by rw [h]
      _ = _ := by norm_num
  rw [hc]
  norm_num

def occupiedRotation (n : ℕ) : Field :=
  uniformPhaseState (19 / 2) (513 / 32) (Complex.I ^ n)

private theorem occupied_rotation_phase_norm (n : ℕ) :
    Complex.normSq (Complex.I ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Complex.normSq_mul, ih, Complex.normSq_I]
      ring

private theorem occupied_rotation_phase_two (n : ℕ) :
    Complex.I ^ (n + 2) = -(Complex.I ^ n) := by
  rw [pow_add, Complex.I_sq]
  ring

/-- A nonzero occupied, chi-balanced, spatially homogeneous history obeys
the exact native centered field step. The CMB-like field occupies every
site; this theorem does not produce a localized electron. -/
theorem occupied_rotation_is_native_step (n : ℕ) :
    next occupiedRotationStep (occupiedRotation n)
      (occupiedRotation (n + 1)) = occupiedRotation (n + 2) := by
  have hforce (site : CubicSite) :
      gradP (occupiedRotation (n + 1)) site =
        (fun component => if component = 0 then
          (355585 / 1024 : ℂ) * (513 / 32 : ℂ) *
            Complex.I ^ (n + 1) else 0) ∧
      gradC (occupiedRotation (n + 1)) site = 0 := by
    exact occupied_uniform_phase_forces (Complex.I ^ (n + 1))
      (occupied_rotation_phase_norm (n + 1)) site
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext site component
    have hs := hforce site
    simp only [next, advance]
    rw [congrFun hs.1 component]
    fin_cases component
    · simp [occupiedRotation, uniformPhaseState,
        occupied_rotation_phase_two]
      linear_combination
        (-(513 / 32 : ℂ) * Complex.I ^ (n + 1)) *
          occupied_rotation_step_frequency
    · simp [occupiedRotation, uniformPhaseState]
    · simp [occupiedRotation, uniformPhaseState]
  · funext site component
    have hs := hforce site
    simp only [next, advance]
    rw [congrFun hs.2 component]
    fin_cases component <;>
      norm_num [occupiedRotation, uniformPhaseState]

theorem occupied_rotation_freely_evolves :
    LeanEinstein.Stage1.FreelyEvolves occupiedRotationStep occupiedRotation := by
  intro n
  rw [← occupied_rotation_is_native_step n]
  exact next_step occupiedRotationStep
    (occupiedRotation n) (occupiedRotation (n + 1))

theorem occupied_rotation_matter_density (n : ℕ) (site : CubicSite) :
    LeanEinstein.V37Substrate.density ((occupiedRotation n).psi site) =
      (513 / 32 : ℝ) ^ 2 := by
  change LeanEinstein.V37Substrate.density
      ((uniformPhaseState (19 / 2) (513 / 32) (Complex.I ^ n)).psi site) = _
  rw [uniform_phase_psi_density, occupied_rotation_phase_norm]
  ring

theorem occupied_rotation_matter_positive (n : ℕ) (site : CubicSite) :
    0 < LeanEinstein.V37Substrate.density ((occupiedRotation n).psi site) := by
  rw [occupied_rotation_matter_density]
  norm_num

/-- The occupied control's chi clock differs from the reference-vacuum
clock. This is the native local calibration, not a cube-counting readout. -/
theorem occupied_rotation_chi_clock (n : ℕ) (site : CubicSite) :
    LeanEinstein.V37CycleClockLoad.clock (occupiedRotation n) site = 1 / 2 := by
  unfold LeanEinstein.V37CycleClockLoad.clock LeanEinstein.V37CycleClockLoad.y
  change Real.sqrt (LeanEinstein.V37Substrate.density
      ((uniformPhaseState (19 / 2) (513 / 32) (Complex.I ^ n)).chi site)) /
        LeanEinstein.V37Substrate.chi0 = 1 / 2
  rw [uniform_phase_chi_density]
  norm_num [LeanEinstein.V37Substrate.chi0]

#print axioms native_layer_laplacian
#print axioms chi_layer_gradient
#print axioms occupied_layer_matter_gradient
#print axioms occupied_layer_chi_gradient
#print axioms homogeneous_occupied_chi_balance
#print axioms homogeneous_occupied_psi_force
#print axioms uniform_phase_matter_gradient
#print axioms uniform_phase_chi_gradient
#print axioms occupied_uniform_phase_forces
#print axioms occupied_rotation_is_native_step
#print axioms occupied_rotation_freely_evolves
#print axioms occupied_rotation_matter_positive
#print axioms occupied_rotation_chi_clock

end
end LeanLanglandDerivation
