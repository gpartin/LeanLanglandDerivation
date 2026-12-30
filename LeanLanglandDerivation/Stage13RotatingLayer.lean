import LeanLanglandDerivation.Stage12OccupiedTangent

/-! Native forces for a phase-rotating planar profile. These are conditional
equations, not an existence theorem for a surface profile. -/

namespace LeanLanglandDerivation

open LeanDirac Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics

noncomputable section

def rotatingLayer (r u : ℤ → ℝ) (phase : ℂ) : Field where
  psi := fun site component =>
    if component = 0 then (u (site 2) : ℂ) * phase else 0
  chi := fun site component =>
    if component = 2 then (r (site 2) : ℂ) else 0

private theorem rotating_layer_psi_density (r u : ℤ → ℝ) (phase : ℂ)
    (site : CubicSite) :
    LeanEinstein.V37Substrate.density ((rotatingLayer r u phase).psi site) =
      u (site 2) ^ 2 * Complex.normSq phase := by
  simp [LeanEinstein.V37Substrate.density, rotatingLayer,
    Fin.sum_univ_succ, Complex.normSq_mul]
  ring
  tauto

private theorem rotating_layer_chi_density (r u : ℤ → ℝ) (phase : ℂ)
    (site : CubicSite) :
    LeanEinstein.V37Substrate.density ((rotatingLayer r u phase).chi site) =
      r (site 2) ^ 2 := by
  simp [LeanEinstein.V37Substrate.density, rotatingLayer,
    Fin.sum_univ_succ]
  ring

private theorem rotating_layer_area_lap (r u : ℤ → ℝ) (phase : ℂ)
    (site : CubicSite) :
    areaLap (rotatingLayer r u phase) site 1 =
      -6 * (2 * (r (site 2) * u (site 2) : ℂ) -
        (r (site 2 + 1) * u (site 2 + 1) : ℂ) -
        (r (site 2 - 1) * u (site 2 - 1) : ℂ)) * phase := by
  have hfun :
      (fun s => W (rotatingLayer r u phase) s 1) =
        layerScalar (fun z => -((r z * u z : ℝ) : ℂ) * phase) := by
    funext s
    simp [W, rotatingLayer, LeanEinstein.V37Substrate.wedge, layerScalar]
    ring
  change scalarC19Laplacian infiniteGeometry
      (fun s => W (rotatingLayer r u phase) s 1) site = _
  rw [hfun, native_layer_laplacian]
  push_cast
  ring

private theorem rotating_layer_chi_lap (r u : ℤ → ℝ) (phase : ℂ)
    (site : CubicSite) :
    lap (rotatingLayer r u phase).chi site 2 =
      6 * (2 * (r (site 2) : ℂ) -
        (r (site 2 + 1) : ℂ) - (r (site 2 - 1) : ℂ)) := by
  change scalarC19Laplacian infiniteGeometry
      (layerScalar (fun z => (r z : ℂ))) site = _
  exact native_layer_laplacian (fun z => (r z : ℂ)) site

theorem rotating_layer_matter_force (r u : ℤ → ℝ) (phase : ℂ)
    (hphase : Complex.normSq phase = 1) (site : CubicSite) :
    gradP (rotatingLayer r u phase) site 0 =
      (((r (site 2) ^ 2 + u (site 2) ^ 2 : ℝ) : ℂ) *
          (u (site 2) : ℂ) +
        (12 / 361 : ℂ) * (r (site 2) : ℂ) *
          (2 * (r (site 2) * u (site 2) : ℂ) -
            (r (site 2 + 1) * u (site 2 + 1) : ℂ) -
            (r (site 2 - 1) * u (site 2 - 1) : ℂ))) * phase := by
  unfold gradP
  simp only [matterGradient, c3Add, c3ScaleReal, adj]
  rw [rotating_layer_psi_density, rotating_layer_chi_density,
    rotating_layer_area_lap, hphase]
  simp [rotatingLayer]
  ring

theorem rotating_layer_chi_force (r u : ℤ → ℝ) (phase : ℂ)
    (hphase : Complex.normSq phase = 1) (site : CubicSite) :
    gradC (rotatingLayer r u phase) site 2 =
      ((u (site 2) ^ 2 + 3 * (r (site 2) ^ 2 - 361) ^ 5 / 19 ^ 8 : ℝ) : ℂ) *
          (r (site 2) : ℂ) +
        (12 / 361 : ℂ) * (u (site 2) : ℂ) *
          (2 * (r (site 2) * u (site 2) : ℂ) -
            (r (site 2 + 1) * u (site 2 + 1) : ℂ) -
            (r (site 2 - 1) * u (site 2 - 1) : ℂ)) +
        12 * (2 * (r (site 2) : ℂ) -
          (r (site 2 + 1) : ℂ) - (r (site 2 - 1) : ℂ)) := by
  unfold gradC
  simp only [regulatorGradient, c3Add, c3ScaleReal, adj]
  rw [rotating_layer_psi_density, rotating_layer_chi_density,
    rotating_layer_area_lap, rotating_layer_chi_lap, hphase]
  simp [rotatingLayer]
  have hp : (starRingEnd ℂ) phase * phase = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hphase
  push_cast
  ring_nf at hp ⊢
  rw [show 1 + site 2 = site 2 + 1 by omega,
    show -1 + site 2 = site 2 - 1 by omega]
  linear_combination
    ((u (site 2) : ℂ) *
      (2 * (r (site 2) * u (site 2) : ℂ) -
        (r (site 2 + 1) * u (site 2 + 1) : ℂ) -
        (r (site 2 - 1) * u (site 2 - 1) : ℂ)) *
      (12 / 361 : ℂ)) * hp

private theorem rotating_layer_area_other_zero (r u : ℤ → ℝ)
    (phase : ℂ) (site : CubicSite) (component : Fin 3)
    (hc : component ≠ 1) :
    areaLap (rotatingLayer r u phase) site component = 0 := by
  fin_cases component <;>
    simp_all [areaLap, lap, scalarC19Laplacian, W, rotatingLayer,
      LeanEinstein.V37Substrate.wedge]

theorem rotating_layer_other_matter_zero (r u : ℤ → ℝ) (phase : ℂ)
    (site : CubicSite) (component : Fin 3) (hc : component ≠ 0) :
    gradP (rotatingLayer r u phase) site component = 0 := by
  have ha := rotating_layer_area_other_zero r u phase site 2 (by decide)
  unfold gradP
  fin_cases component <;>
    simp_all [matterGradient, adj, c3Add, c3ScaleReal, rotatingLayer]

theorem rotating_layer_other_chi_zero (r u : ℤ → ℝ) (phase : ℂ)
    (site : CubicSite) (component : Fin 3) (hc : component ≠ 2) :
    gradC (rotatingLayer r u phase) site component = 0 := by
  have ha := rotating_layer_area_other_zero r u phase site 0 (by decide)
  unfold gradC
  fin_cases component <;>
    simp_all [regulatorGradient, adj, c3Add, c3ScaleReal,
      rotatingLayer, lap,
      scalarC19Laplacian]

/-- The two spatial force-balance equations. They retain every native
normal-direction stencil term and specify the occupied bulk frequency. -/
def RotatingProfileEquations (r u : ℤ → ℝ) : Prop :=
  ∀ z : ℤ,
    (((r z ^ 2 + u z ^ 2 : ℝ) : ℂ) * (u z : ℂ) +
      (12 / 361 : ℂ) * (r z : ℂ) *
        (2 * (r z * u z : ℂ) - (r (z + 1) * u (z + 1) : ℂ) -
          (r (z - 1) * u (z - 1) : ℂ)) =
        (355585 / 1024 : ℂ) * (u z : ℂ)) ∧
    (((u z ^ 2 + 3 * (r z ^ 2 - 361) ^ 5 / 19 ^ 8 : ℝ) : ℂ) *
        (r z : ℂ) +
      (12 / 361 : ℂ) * (u z : ℂ) *
        (2 * (r z * u z : ℂ) - (r (z + 1) * u (z + 1) : ℂ) -
          (r (z - 1) * u (z - 1) : ℂ)) +
      12 * (2 * (r z : ℂ) - (r (z + 1) : ℂ) -
        (r (z - 1) : ℂ)) = 0)

theorem rotating_profile_native_forces (r u : ℤ → ℝ)
    (hprofile : RotatingProfileEquations r u) (phase : ℂ)
    (hphase : Complex.normSq phase = 1) (site : CubicSite) :
    gradP (rotatingLayer r u phase) site =
      (fun component => if component = 0 then
        (355585 / 1024 : ℂ) * (u (site 2) : ℂ) * phase else 0) ∧
    gradC (rotatingLayer r u phase) site = 0 := by
  constructor
  · funext component
    by_cases hc : component = 0
    · subst component
      rw [rotating_layer_matter_force r u phase hphase site]
      simp only [ite_true]
      rw [(hprofile (site 2)).1]
    · rw [rotating_layer_other_matter_zero r u phase site component hc]
      simp [hc]
  · funext component
    by_cases hc : component = 2
    · subst component
      rw [rotating_layer_chi_force r u phase hphase site]
      exact (hprofile (site 2)).2
    · exact rotating_layer_other_chi_zero r u phase site component hc

def rotatingProfileHistory (r u : ℤ → ℝ) (n : ℕ) : Field :=
  rotatingLayer r u (Complex.I ^ n)

private theorem rotating_profile_phase_norm (n : ℕ) :
    Complex.normSq (Complex.I ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Complex.normSq_mul, ih, Complex.normSq_I]
      ring

private theorem rotating_profile_phase_two (n : ℕ) :
    Complex.I ^ (n + 2) = -(Complex.I ^ n) := by
  rw [pow_add, Complex.I_sq]
  ring

/-- Any exact solution of the displayed coupled spatial recurrences lifts
to an exact native time history. This theorem assumes a profile exists; it
does not construct a localized solution or a Dirac bound state. -/
theorem rotating_profile_is_native_step (r u : ℤ → ℝ)
    (hprofile : RotatingProfileEquations r u) (n : ℕ) :
    next occupiedRotationStep (rotatingProfileHistory r u n)
      (rotatingProfileHistory r u (n + 1)) =
        rotatingProfileHistory r u (n + 2) := by
  have hforce (site : CubicSite) :
      gradP (rotatingProfileHistory r u (n + 1)) site =
        (fun component => if component = 0 then
          (355585 / 1024 : ℂ) * (u (site 2) : ℂ) *
            Complex.I ^ (n + 1) else 0) ∧
      gradC (rotatingProfileHistory r u (n + 1)) site = 0 := by
    exact rotating_profile_native_forces r u hprofile
      (Complex.I ^ (n + 1)) (rotating_profile_phase_norm (n + 1)) site
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext site component
    have hs := hforce site
    simp only [next, advance]
    rw [congrFun hs.1 component]
    fin_cases component
    · simp [rotatingProfileHistory, rotatingLayer,
        rotating_profile_phase_two]
      linear_combination
        (-(u (site 2) : ℂ) * Complex.I ^ (n + 1)) *
          occupied_rotation_step_frequency
    · simp [rotatingProfileHistory, rotatingLayer]
    · simp [rotatingProfileHistory, rotatingLayer]
  · funext site component
    have hs := hforce site
    simp only [next, advance]
    rw [congrFun hs.2 component]
    fin_cases component <;>
      simp [rotatingProfileHistory, rotatingLayer] <;> ring

theorem rotating_profile_freely_evolves (r u : ℤ → ℝ)
    (hprofile : RotatingProfileEquations r u) :
    LeanEinstein.Stage1.FreelyEvolves occupiedRotationStep
      (rotatingProfileHistory r u) := by
  intro n
  rw [← rotating_profile_is_native_step r u hprofile n]
  exact next_step occupiedRotationStep
    (rotatingProfileHistory r u n)
    (rotatingProfileHistory r u (n + 1))

/-- The existing inhabitant clock for any rotating layer profile is set
by the local chi magnitude. An interface with chi=0 on a site has a stopped
clock there; a sign change across a bond need not have this problem. -/
theorem rotating_profile_chi_clock (r u : ℤ → ℝ) (n : ℕ)
    (site : CubicSite) :
    LeanEinstein.V37CycleClockLoad.clock (rotatingProfileHistory r u n) site =
      |r (site 2)| / 19 := by
  unfold LeanEinstein.V37CycleClockLoad.clock LeanEinstein.V37CycleClockLoad.y
  change Real.sqrt (LeanEinstein.V37Substrate.density
      ((rotatingLayer r u (Complex.I ^ n)).chi site)) /
        LeanEinstein.V37Substrate.chi0 = _
  rw [rotating_layer_chi_density, Real.sqrt_sq_eq_abs]
  norm_num [LeanEinstein.V37Substrate.chi0]

#print axioms rotating_layer_matter_force
#print axioms rotating_layer_chi_force
#print axioms rotating_profile_native_forces
#print axioms rotating_profile_freely_evolves
#print axioms rotating_profile_chi_clock

end
end LeanLanglandDerivation
