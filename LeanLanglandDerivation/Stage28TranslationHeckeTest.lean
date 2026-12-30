import LeanLanglandDerivation.Stage27RotatingCoreFrame

/-! Translation is a genuine symmetry of the exact native two-field update.
Its group law is additive in displacement. This tests whether labeling the
translations by primes could supply multiplicative Hecke operators. -/

namespace LeanLanglandDerivation
set_option maxHeartbeats 50000
open LeanEinstein.Stage1.InfiniteDynamics
open Stage1Native Stage1Native.SharedAction

def siteShift (v x : CubicSite) : CubicSite := fun j => x j + v j

def fieldShift (v : CubicSite) (q : Field) : Field :=
  ⟨fun x => q.psi (siteShift v x), fun x => q.chi (siteShift v x)⟩

theorem siteShift_neighbor (v x : CubicSite) (d : LeanDirac.C19Neighbor) :
    siteShift v (infiniteGeometry.neighbor x d) =
      infiniteGeometry.neighbor (siteShift v x) d := by
  funext j
  simp [siteShift, infiniteGeometry]
  omega

theorem shift_lap (v : CubicSite) (f : CubicSite → C3) (x : CubicSite) :
    lap (fun y => f (siteShift v y)) x = lap f (siteShift v x) := by
  funext j
  exact scalarC19Laplacian_equivariant infiniteGeometry (siteShift v)
    (Equiv.refl _) (by intro d; rfl) (siteShift_neighbor v)
    (fun y => f y j) x

theorem shift_area_lap (v : CubicSite) (q : Field) (x : CubicSite) :
    areaLap (fieldShift v q) x = areaLap q (siteShift v x) := by
  exact shift_lap v (W q) x

theorem shift_gradP (v : CubicSite) (q : Field) (x : CubicSite) :
    gradP (fieldShift v q) x = gradP q (siteShift v x) := by
  unfold gradP
  rw [shift_area_lap]
  rfl

theorem shift_gradC (v : CubicSite) (q : Field) (x : CubicSite) :
    gradC (fieldShift v q) x = gradC q (siteShift v x) := by
  unfold gradC
  rw [shift_area_lap]
  exact congrArg (regulatorGradient (q.psi (siteShift v x))
    (q.chi (siteShift v x)) (areaLap q (siteShift v x)))
    (shift_lap v q.chi x)

/-- Unlike prepared cover sums, the native translation does commute with
the complete nonlinear matter/chi step. -/
theorem shift_next (v : CubicSite) (h : ℝ) (old now : Field) :
    next h (fieldShift v old) (fieldShift v now) =
      fieldShift v (next h old now) := by
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext x j
    change advance h (old.psi (siteShift v x)) (now.psi (siteShift v x))
      (gradP (fieldShift v now) x) j =
      advance h (old.psi (siteShift v x)) (now.psi (siteShift v x))
        (gradP now (siteShift v x)) j
    rw [shift_gradP]
  · funext x j
    change advance h (old.chi (siteShift v x)) (now.chi (siteShift v x))
      (gradC (fieldShift v now) x) j =
      advance h (old.chi (siteShift v x)) (now.chi (siteShift v x))
        (gradC now (siteShift v x)) j
    rw [shift_gradC]

theorem shift_composition (v w : CubicSite) (q : Field) :
    fieldShift v (fieldShift w q) =
      fieldShift (fun j => v j + w j) q := by
  have hs (x : CubicSite) :
      siteShift w (siteShift v x) =
        siteShift (fun j => v j + w j) x := by
    funext i
    dsimp [siteShift]
    omega
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext x j
    exact congrArg (fun z => q.psi z j) (hs x)
  · funext x j
    exact congrArg (fun z => q.chi z j) (hs x)

/-- A natural indexing of native translations by positive integer distance
is additive, so the coprime Hecke product already fails at indices 2,3. -/
def axisShift (n : ℕ) : CubicSite := fun j => if j = 0 then (n : ℤ) else 0

def pointMatter : Field :=
  ⟨fun x => if x = (fun _ => 0 : CubicSite) then ![1, 0, 0] else 0,
   fun _ => 0⟩

theorem prime_translation_not_multiplicative :
    fieldShift (axisShift 2) (fieldShift (axisShift 3) pointMatter) ≠
      fieldShift (axisShift 6) pointMatter := by
  intro heq
  let x : CubicSite := fun j => if j = 0 then -5 else 0
  have h := congrFun (congrFun (congrArg LeanEinstein.V37Substrate.State.psi heq)
    x) 0
  have hl : siteShift (axisShift 3) (siteShift (axisShift 2) x) =
      (fun _ => 0 : CubicSite) := by
    funext j
    fin_cases j <;> norm_num [siteShift, axisShift, x]
  have hr : siteShift (axisShift 6) x ≠ (fun _ => 0 : CubicSite) := by
    intro he
    have hj := congrFun he 0
    norm_num [siteShift, axisShift, x] at hj
  simp [fieldShift, pointMatter, hl, hr] at h

/-- Even the exceptional index-two case, where two displacements add to
the numerical index four, has no weight-two `+2 I` return term. -/
theorem prime_two_translation_no_hecke_return :
    (fieldShift (axisShift 2) (fieldShift (axisShift 2) pointMatter)).psi
        (fun _ => 0) 0 ≠
      (fieldShift (axisShift 4) pointMatter).psi (fun _ => 0) 0 +
        (2 : ℂ) * pointMatter.psi (fun _ => 0) 0 := by
  have htwo : siteShift (axisShift 2)
      (siteShift (axisShift 2) (fun _ => 0 : CubicSite)) ≠
        (fun _ => 0 : CubicSite) := by
    intro he
    have hj := congrFun he 0
    norm_num [siteShift, axisShift] at hj
  have hfour : siteShift (axisShift 4) (fun _ => 0 : CubicSite) ≠
      (fun _ => 0 : CubicSite) := by
    intro he
    have hj := congrFun he 0
    norm_num [siteShift, axisShift] at hj
  simp [fieldShift, pointMatter, htwo, hfour]

#print axioms shift_next
#print axioms shift_composition
#print axioms prime_translation_not_multiplicative
#print axioms prime_two_translation_no_hecke_return

end LeanLanglandDerivation
