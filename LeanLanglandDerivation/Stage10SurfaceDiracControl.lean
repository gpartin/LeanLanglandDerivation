import LeanLanglandDerivation.Stage9PlanarRefinementTest
import C19Core.Action

/-! A second-order psi calculation around an arbitrary static chi texture
using the *current* substrate action, including its chi spring. This does
not posit a surface mass wall or import the older quartic reference action. -/

namespace LeanLanglandDerivation

open LeanDirac BigOperators

noncomputable section

variable {Site Edge : Type}

def psiPerturbation (chi psi : Site → LeanDirac.C3) (eps : ℝ) :
    LeanDirac.State Site where
  chi := chi
  psi := fun site component => (eps : ℂ) * psi site component

theorem density_real_scaled (eps : ℝ) (v : LeanDirac.C3) :
    LeanDirac.density (fun component => (eps : ℂ) * v component) =
      eps ^ 2 * LeanDirac.density v := by
  simp [LeanDirac.density, Complex.normSq_mul, Finset.mul_sum, pow_two]

/-- The on-site quadratic coefficient of psi is the *nonnegative squared
norm* of chi. Rotating chi at fixed norm does not reverse this coefficient. -/
theorem substrate_onsite_psi_expansion (r eps : ℝ)
    (chi psi : Site → LeanDirac.C3) (site : Site) :
    LeanDirac.substrateSitePotential r (psiPerturbation chi psi eps) site =
      LeanDirac.substrateRadialWell r (LeanDirac.density (chi site)) +
      eps ^ 2 * (LeanDirac.density (chi site) *
        LeanDirac.density (psi site) / 2) +
      eps ^ 4 * LeanDirac.density (psi site) ^ 2 / 4 := by
  simp only [LeanDirac.substrateSitePotential, psiPerturbation]
  rw [density_real_scaled]
  ring

theorem substrate_onsite_mass_nonnegative (chi psi : Site → LeanDirac.C3)
    (site : Site) :
    0 ≤ LeanDirac.density (chi site) *
      LeanDirac.density (psi site) / 2 := by
  exact div_nonneg
    (mul_nonneg (LeanDirac.density_nonnegative _) (LeanDirac.density_nonnegative _))
    (by norm_num)

theorem fixed_norm_onsite_mass (r : ℝ)
    (chi psi : Site → LeanDirac.C3) (site : Site)
    (hnorm : LeanDirac.density (chi site) = r ^ 2) :
    LeanDirac.density (chi site) * LeanDirac.density (psi site) / 2 =
      r ^ 2 * LeanDirac.density (psi site) / 2 := by
  rw [hnorm]

theorem wedge_real_scaled_second (eps : ℝ) (chi psi : LeanDirac.C3) :
    LeanDirac.wedge chi (fun component => (eps : ℂ) * psi component) =
      fun component => (eps : ℂ) * LeanDirac.wedge chi psi component := by
  funext component
  fin_cases component <;> simp [LeanDirac.wedge] <;> ring

def psiBondQuadratic (r : ℝ) (chi psi : Site → LeanDirac.C3)
    (edge : LeanDirac.Bond Site) : ℝ :=
  edge.weight / (2 * r ^ 2) * LeanDirac.density
    (LeanDirac.difference
      (LeanDirac.wedge (chi edge.source) (psi edge.source))
      (LeanDirac.wedge (chi edge.target) (psi edge.target)))

/-- The bond response to psi is exactly quadratic, with the actual chi
orientation retained at each endpoint. -/
theorem substrate_bond_psi_expansion (r eps : ℝ)
    (chi psi : Site → LeanDirac.C3) (edge : LeanDirac.Bond Site) :
    LeanDirac.exteriorAreaBond r (psiPerturbation chi psi eps) edge =
      eps ^ 2 * psiBondQuadratic r chi psi edge := by
  unfold LeanDirac.exteriorAreaBond psiBondQuadratic
  simp only [psiPerturbation, wedge_real_scaled_second]
  have hdiff :
      LeanDirac.difference
          (fun component => (eps : ℂ) *
            LeanDirac.wedge (chi edge.source) (psi edge.source) component)
          (fun component => (eps : ℂ) *
            LeanDirac.wedge (chi edge.target) (psi edge.target) component) =
        fun component => (eps : ℂ) *
          LeanDirac.difference
            (LeanDirac.wedge (chi edge.source) (psi edge.source))
            (LeanDirac.wedge (chi edge.target) (psi edge.target)) component := by
    funext component
    simp [LeanDirac.difference]
    ring
  rw [hdiff, density_real_scaled]
  ring

theorem psi_bond_quadratic_nonnegative (r : ℝ) (hr : r ≠ 0)
    (chi psi : Site → LeanDirac.C3) (edge : LeanDirac.Bond Site)
    (hw : 0 ≤ edge.weight) :
    0 ≤ psiBondQuadratic r chi psi edge := by
  unfold psiBondQuadratic
  exact mul_nonneg (div_nonneg hw (by positivity))
    (LeanDirac.density_nonnegative _)

def psiTextureQuadratic [Fintype Site] [Fintype Edge]
    (r : ℝ) (chi psi : Site → LeanDirac.C3)
    (bond : Edge → LeanDirac.Bond Site) : ℝ :=
  (∑ site, LeanDirac.density (chi site) *
      LeanDirac.density (psi site) / 2) +
    ∑ edge, psiBondQuadratic r chi psi (bond edge)

/-- Exact action-level expansion around any static chi texture. The chi
spring is present in the baseline and cancels in the psi perturbation. -/
theorem substrate_texture_psi_expansion [Fintype Site] [Fintype Edge]
    (r eps : ℝ) (chi psi : Site → LeanDirac.C3)
    (bond : Edge → LeanDirac.Bond Site) :
    LeanDirac.substratePotential r (psiPerturbation chi psi eps) bond =
      LeanDirac.substratePotential r (psiPerturbation chi psi 0) bond +
        eps ^ 2 * psiTextureQuadratic r chi psi bond +
        eps ^ 4 / 4 * ∑ site, LeanDirac.density (psi site) ^ 2 := by
  have hsite0 (site : Site) :
      LeanDirac.substrateSitePotential r (psiPerturbation chi psi 0) site =
        LeanDirac.substrateRadialWell r (LeanDirac.density (chi site)) := by
    simpa using substrate_onsite_psi_expansion r 0 chi psi site
  have hbond0 (edge : LeanDirac.Bond Site) :
      LeanDirac.exteriorAreaBond r (psiPerturbation chi psi 0) edge = 0 := by
    simpa using substrate_bond_psi_expansion r 0 chi psi edge
  unfold LeanDirac.substratePotential psiTextureQuadratic
  simp_rw [substrate_onsite_psi_expansion r eps chi psi,
    substrate_bond_psi_expansion r eps chi psi,
    hsite0, hbond0]
  simp only [psiPerturbation, LeanDirac.substrateChiSpringBond,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const_zero]
  have hquartic :
      (∑ site, eps ^ 4 * LeanDirac.density (psi site) ^ 2 / 4) =
        eps ^ 4 / 4 * ∑ site, LeanDirac.density (psi site) ^ 2 := by
    calc
      _ = ∑ site, (eps ^ 4 / 4) * LeanDirac.density (psi site) ^ 2 := by
        apply Finset.sum_congr rfl
        intro site _
        ring
      _ = _ := by rw [Finset.mul_sum]
  rw [hquartic]
  ring

/-- The psi tangent energy cannot dip below its on-site term, regardless
of the orientation of chi. -/
theorem psi_texture_quadratic_lower_bound [Fintype Site] [Fintype Edge]
    (r : ℝ) (hr : r ≠ 0) (chi psi : Site → LeanDirac.C3)
    (bond : Edge → LeanDirac.Bond Site)
    (hw : ∀ edge, 0 ≤ (bond edge).weight) :
    (∑ site, LeanDirac.density (chi site) *
      LeanDirac.density (psi site) / 2) ≤
        psiTextureQuadratic r chi psi bond := by
  unfold psiTextureQuadratic
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun edge _ =>
    psi_bond_quadratic_nonnegative r hr chi psi (bond edge) (hw edge)))

/-- A fixed-magnitude chi interface cannot lower the psi tangent energy
below the uniform on-site mass floor. This is a quadratic-form statement,
not a classification of all eigenmodes or nonlinear localized states. -/
theorem fixed_norm_texture_mass_floor [Fintype Site] [Fintype Edge]
    (r : ℝ) (hr : r ≠ 0) (chi psi : Site → LeanDirac.C3)
    (bond : Edge → LeanDirac.Bond Site)
    (hnorm : ∀ site, LeanDirac.density (chi site) = r ^ 2)
    (hw : ∀ edge, 0 ≤ (bond edge).weight) :
    r ^ 2 / 2 * (∑ site, LeanDirac.density (psi site)) ≤
      psiTextureQuadratic r chi psi bond := by
  calc
    _ = ∑ site, LeanDirac.density (chi site) *
        LeanDirac.density (psi site) / 2 := by
      simp_rw [hnorm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro site _
      ring
    _ ≤ _ := psi_texture_quadratic_lower_bound r hr chi psi bond hw

/-- The normalized action fixes this mass-floor coefficient at 19². -/
theorem normalized_texture_mass_floor [Fintype Site] [Fintype Edge]
    (chi psi : Site → LeanDirac.C3)
    (bond : Edge → LeanDirac.Bond Site)
    (hnorm : ∀ site, LeanDirac.density (chi site) = LeanDirac.chi0 ^ 2)
    (hw : ∀ edge, 0 ≤ (bond edge).weight) :
    (361 / 2 : ℝ) * (∑ site, LeanDirac.density (psi site)) ≤
      psiTextureQuadratic LeanDirac.chi0 chi psi bond := by
  convert fixed_norm_texture_mass_floor LeanDirac.chi0
      (by norm_num [LeanDirac.chi0]) chi psi bond hnorm hw using 1
  norm_num [LeanDirac.chi0]

#print axioms substrate_onsite_psi_expansion
#print axioms fixed_norm_onsite_mass
#print axioms substrate_bond_psi_expansion
#print axioms substrate_texture_psi_expansion
#print axioms psi_texture_quadratic_lower_bound
#print axioms fixed_norm_texture_mass_floor
#print axioms normalized_texture_mass_floor

end
end LeanLanglandDerivation
