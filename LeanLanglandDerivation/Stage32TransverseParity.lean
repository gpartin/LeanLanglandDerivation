import LeanLanglandDerivation.Stage31TransverseCoreChannels

/-! An exact internal sign symmetry of the unchanged native action-derived
update. The prepared live core is fixed; its transverse chi/matter
directions are odd. This supplies a structural component-sector gate,
not an eight-component Dirac representation. -/

namespace LeanLanglandDerivation
open LeanEinstein.V37Substrate LeanEinstein.Stage1.InfiniteDynamics
open Stage1Native Stage1Native.SharedAction
open scoped ComplexConjugate

def parityChi (c : C3) : C3 := ![c 0, -c 1, c 2]
def parityPsi (p : C3) : C3 := ![-p 0, p 1, -p 2]
def parityArea (w : C3) : C3 := ![w 0, -w 1, w 2]
def parityField (q : Field) : Field :=
  ⟨fun x => parityPsi (q.psi x), fun x => parityChi (q.chi x)⟩
def negateField (q : Field) : Field :=
  ⟨fun x j => -q.psi x j, fun x j => -q.chi x j⟩

theorem parity_involution (q : Field) :
    parityField (parityField q) = q := by
  apply congrArg₂ State.mk
  · funext x j
    fin_cases j <;> simp [parityField, parityPsi]
  · funext x j
    fin_cases j <;> simp [parityField, parityChi]

theorem parity_wedge (c p : C3) :
    wedge (parityChi c) (parityPsi p) = parityArea (wedge c p) := by
  funext j
  fin_cases j <;>
    simp [wedge, parityChi, parityPsi, parityArea]; ring

theorem parity_chi_density (c : C3) :
    density (parityChi c) = density c := by
  simp [density, parityChi, Fin.sum_univ_succ]

theorem parity_psi_density (p : C3) :
    density (parityPsi p) = density p := by
  simp [density, parityPsi, Fin.sum_univ_succ]

theorem parity_matter_adjoint (c w : C3) :
    adj (parityChi c) (parityArea w) = parityPsi (adj c w) := by
  funext j
  fin_cases j <;>
    simp [adj, parityChi, parityArea, parityPsi] <;> ring

theorem parity_chi_adjoint (p w : C3) :
    adj (parityPsi p) (parityArea w) = parityChi (adj p w) := by
  funext j
  fin_cases j <;>
    simp [adj, parityPsi, parityArea, parityChi]; ring

private theorem scalar_lap_neg (f : CubicSite → ℂ) (x : CubicSite) :
    scalarC19Laplacian infiniteGeometry (fun y => -f y) x =
      -scalarC19Laplacian infiniteGeometry f x := by
  unfold scalarC19Laplacian
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem parity_chi_lap (f : CubicSite → C3) (x : CubicSite) :
    lap (fun y => parityChi (f y)) x = parityChi (lap f x) := by
  funext j
  fin_cases j
  · rfl
  · exact scalar_lap_neg (fun y => f y 1) x
  · rfl

theorem parity_area_lap (f : CubicSite → C3) (x : CubicSite) :
    lap (fun y => parityArea (f y)) x = parityArea (lap f x) := by
  funext j
  fin_cases j
  · rfl
  · exact scalar_lap_neg (fun y => f y 1) x
  · rfl

theorem parity_field_area_lap (q : Field) (x : CubicSite) :
    areaLap (parityField q) x = parityArea (areaLap q x) := by
  change lap (fun y => wedge (parityChi (q.chi y))
    (parityPsi (q.psi y))) x = _
  simp_rw [parity_wedge]
  exact parity_area_lap (W q) x

theorem parity_gradP (q : Field) (x : CubicSite) :
    gradP (parityField q) x = parityPsi (gradP q x) := by
  change matterGradient (parityPsi (q.psi x)) (parityChi (q.chi x))
    (areaLap (parityField q) x) = _
  rw [parity_field_area_lap]
  unfold matterGradient gradP
  rw [parity_chi_density, parity_psi_density, parity_matter_adjoint]
  funext j
  fin_cases j <;>
    simp [c3Add, c3ScaleReal, parityPsi] <;> ring

theorem parity_gradC (q : Field) (x : CubicSite) :
    gradC (parityField q) x = parityChi (gradC q x) := by
  change regulatorGradient (parityPsi (q.psi x))
    (parityChi (q.chi x)) (areaLap (parityField q) x)
    (lap (fun y => parityChi (q.chi y)) x) = _
  rw [parity_field_area_lap, parity_chi_lap]
  unfold regulatorGradient gradC
  rw [parity_chi_density, parity_psi_density, parity_chi_adjoint]
  funext j
  fin_cases j <;>
    simp [c3Add, c3ScaleReal, parityChi]; ring

theorem parity_native_next (h : ℝ) (old now : Field) :
    next h (parityField old) (parityField now) =
      parityField (next h old now) := by
  apply congrArg₂ State.mk
  · funext x j
    have he := congrFun (parity_gradP now x) j
    fin_cases j <;>
      simp [next, parityField, advance, parityPsi] at he ⊢ <;>
      rw [he] <;> ring
    exact Or.inl trivial
  · funext x j
    have he := congrFun (parity_gradC now x) j
    fin_cases j <;>
      simp [next, parityField, advance, parityChi] at he ⊢ <;>
      rw [he] <;> ring
    all_goals exact Or.inl trivial

def liveProfileField (c r p : CubicSite → ℂ) : Field :=
  ⟨fun x => liveCorePsi (p x), fun x => liveCoreChi (c x) (r x)⟩

theorem parity_fixes_live_profile (c r p : CubicSite → ℂ) :
    parityField (liveProfileField c r p) = liveProfileField c r p := by
  apply congrArg₂ State.mk
  · funext x j
    fin_cases j <;> simp [liveProfileField, parityPsi, liveCorePsi]
  · funext x j
    fin_cases j <;> simp [liveProfileField, parityChi, liveCoreChi]

def transverseProfileField (u f b : CubicSite → ℂ) : Field :=
  ⟨fun x => transversePsi (f x) (b x), fun x => transverseChi (u x)⟩

theorem parity_flips_transverse_profile (u f b : CubicSite → ℂ) :
    parityField (transverseProfileField u f b) =
      negateField (transverseProfileField u f b) := by
  apply congrArg₂ State.mk
  · funext x j
    fin_cases j <;> simp [transverseProfileField,
      parityPsi, transversePsi]
  · funext x j
    fin_cases j <;> simp [transverseProfileField,
      parityChi, transverseChi]

/-- Every odd field under this exact native symmetry has only middle
chi and transverse matter components. -/
theorem parity_odd_has_transverse_support (q : Field)
    (hq : parityField q = negateField q) (x : CubicSite) :
    q.chi x 0 = 0 ∧ q.psi x 1 = 0 ∧ q.chi x 2 = 0 := by
  have hc0 := congrFun (congrFun (congrArg State.chi hq) x) 0
  have hp1 := congrFun (congrFun (congrArg State.psi hq) x) 1
  have hc2 := congrFun (congrFun (congrArg State.chi hq) x) 2
  change q.chi x 0 = -q.chi x 0 at hc0
  change q.psi x 1 = -q.psi x 1 at hp1
  change q.chi x 2 = -q.chi x 2 at hc2
  constructor
  · linear_combination (1 / 2 : ℂ) * hc0
  constructor
  · linear_combination (1 / 2 : ℂ) * hp1
  · linear_combination (1 / 2 : ℂ) * hc2

/-- The opposite transverse preparations are exactly parity partners,
not merely first-order approximations. The complete update therefore
maps paired histories to paired histories by `parity_native_next`. -/
def perturbedLiveProfile (c r p u f b : CubicSite → ℂ)
    (t : ℂ) : Field :=
  ⟨fun x => ![t * f x, p x, t * b x],
   fun x => ![c x, t * u x, r x]⟩

theorem parity_perturbed_live_profile (c r p u f b : CubicSite → ℂ)
    (t : ℂ) :
    parityField (perturbedLiveProfile c r p u f b t) =
      perturbedLiveProfile c r p u f b (-t) := by
  apply congrArg₂ State.mk
  · funext x j
    fin_cases j <;>
      simp [perturbedLiveProfile, parityPsi]
  · funext x j
    fin_cases j <;>
      simp [perturbedLiveProfile, parityChi]

theorem opposite_transverse_updates_are_parity_partners
    (h : ℝ) (c r p u f b : CubicSite → ℂ) (t : ℂ) :
    next h (perturbedLiveProfile c r p u f b (-t))
        (perturbedLiveProfile c r p u f b (-t)) =
      parityField (next h (perturbedLiveProfile c r p u f b t)
        (perturbedLiveProfile c r p u f b t)) := by
  simpa only [parity_perturbed_live_profile] using
    parity_native_next h (perturbedLiveProfile c r p u f b t)
      (perturbedLiveProfile c r p u f b t)

/-- The centered response of paired opposite transverse inputs has no
component in the occupied matter direction or either background chi
direction, at any perturbation amplitude. -/
theorem paired_update_even_channels_equal
    (h : ℝ) (c r p u f b : CubicSite → ℂ) (t : ℂ)
    (x : CubicSite) :
    let plus := next h (perturbedLiveProfile c r p u f b t)
      (perturbedLiveProfile c r p u f b t)
    let minus := next h (perturbedLiveProfile c r p u f b (-t))
      (perturbedLiveProfile c r p u f b (-t))
    plus.chi x 0 = minus.chi x 0 ∧
      plus.psi x 1 = minus.psi x 1 ∧
      plus.chi x 2 = minus.chi x 2 := by
  dsimp
  have he := opposite_transverse_updates_are_parity_partners
    h c r p u f b t
  have hc0 := congrFun (congrFun (congrArg State.chi he) x) 0
  have hp1 := congrFun (congrFun (congrArg State.psi he) x) 1
  have hc2 := congrFun (congrFun (congrArg State.chi he) x) 2
  simp [parityField, parityChi] at hc0 hc2
  simp [parityField, parityPsi] at hp1
  exact ⟨hc0.symm, hp1.symm, hc2.symm⟩

#print axioms parity_native_next
#print axioms parity_involution
#print axioms parity_fixes_live_profile
#print axioms parity_flips_transverse_profile
#print axioms parity_odd_has_transverse_support
#print axioms parity_perturbed_live_profile
#print axioms opposite_transverse_updates_are_parity_partners
#print axioms paired_update_even_channels_equal

end LeanLanglandDerivation
