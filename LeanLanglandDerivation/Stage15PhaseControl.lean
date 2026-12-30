import LeanLanglandDerivation.Stage14OccupiedWell

/-! The phase channel of the occupied planar recurrence. The two-site
identity explains why relative matter phase matters at a chi sign wall. -/

namespace LeanLanglandDerivation

noncomputable section

open LeanDirac Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics

def complexLayerControl (r : ℤ → ℝ) (a : ℤ → ℂ) : Field where
  psi := fun site component => if component = 0 then a (site 2) else 0
  chi := fun site component => if component = 2 then (r (site 2) : ℂ) else 0

private theorem complex_layer_psi_density (r : ℤ → ℝ) (a : ℤ → ℂ)
    (site : CubicSite) :
    LeanEinstein.V37Substrate.density ((complexLayerControl r a).psi site) =
      Complex.normSq (a (site 2)) := by
  simp [LeanEinstein.V37Substrate.density, complexLayerControl,
    Fin.sum_univ_succ]

private theorem complex_layer_chi_density (r : ℤ → ℝ) (a : ℤ → ℂ)
    (site : CubicSite) :
    LeanEinstein.V37Substrate.density ((complexLayerControl r a).chi site) =
      r (site 2) ^ 2 := by
  simp [LeanEinstein.V37Substrate.density, complexLayerControl,
    Fin.sum_univ_succ]
  ring

private theorem complex_layer_area_lap (r : ℤ → ℝ) (a : ℤ → ℂ)
    (site : CubicSite) :
    areaLap (complexLayerControl r a) site 1 =
      -6 * (2 * (r (site 2) : ℂ) * a (site 2) -
        (r (site 2 + 1) : ℂ) * a (site 2 + 1) -
        (r (site 2 - 1) : ℂ) * a (site 2 - 1)) := by
  have hfun :
      (fun s => W (complexLayerControl r a) s 1) =
        layerScalar (fun z => -(r z : ℂ) * a z) := by
    funext s
    simp [W, complexLayerControl, LeanEinstein.V37Substrate.wedge,
      layerScalar]
  change scalarC19Laplacian infiniteGeometry
      (fun s => W (complexLayerControl r a) s 1) site = _
  rw [hfun, native_layer_laplacian]
  ring

/-- Exact native matter force for arbitrary complex amplitudes on planar
layers. This permits genuine relative phase changes across an interface. -/
theorem complex_layer_matter_force (r : ℤ → ℝ) (a : ℤ → ℂ)
    (site : CubicSite) :
    gradP (complexLayerControl r a) site 0 =
      ((r (site 2) ^ 2 + Complex.normSq (a (site 2)) : ℝ) : ℂ) *
        a (site 2) +
      (12 / 361 : ℂ) * (r (site 2) : ℂ) *
        (2 * (r (site 2) : ℂ) * a (site 2) -
          (r (site 2 + 1) : ℂ) * a (site 2 + 1) -
          (r (site 2 - 1) : ℂ) * a (site 2 - 1)) := by
  unfold gradP
  simp only [matterGradient, c3Add, c3ScaleReal, adj]
  rw [complex_layer_psi_density, complex_layer_chi_density,
    complex_layer_area_lap]
  simp [complexLayerControl]
  ring

def phaseLayerReal (r u v : ℤ → ℝ) (z : ℤ) : ℝ :=
  (r z ^ 2 + u z ^ 2 - rotatingFrequencySquared) * v z +
    (12 / 361) * r z *
      (2 * r z * v z - r (z + 1) * v (z + 1) -
        r (z - 1) * v (z - 1))

/-- Exact imaginary-force expansion for a spatially varying phase
perturbation. The linear coefficient is the phase operator and the first
nonlinear correction is cubic; no continuum limit is used. -/
theorem native_phase_force_expansion (r u v : ℤ → ℝ)
    (eps : ℝ) (site : CubicSite) :
    Complex.im
        (gradP (complexLayerControl r
          (fun z => (u z : ℂ) + Complex.I * ((eps * v z : ℝ) : ℂ))) site 0 -
          (rotatingFrequencySquared : ℂ) *
            ((u (site 2) : ℂ) +
              Complex.I * ((eps * v (site 2) : ℝ) : ℂ))) =
      eps * phaseLayerReal r u v (site 2) + eps ^ 3 * v (site 2) ^ 3 := by
  rw [complex_layer_matter_force]
  simp [phaseLayerReal, rotatingFrequencySquared,
    Complex.normSq_apply, Complex.mul_im, Complex.add_im,
    Complex.sub_im, Complex.I_re, Complex.I_im]
  have hr_re : (((r (site 2) : ℂ) ^ 2).re) = r (site 2) ^ 2 := by
    simp [pow_two, Complex.mul_re]
  have hr_im : (((r (site 2) : ℂ) ^ 2).im) = 0 := by
    simp [pow_two, Complex.mul_im]
  rw [hr_re, hr_im]
  ring

/-- The phase operator really is the derivative of the native matter
force in the spatially varying imaginary direction. -/
theorem native_phase_force_derivative (r u v : ℤ → ℝ)
    (site : CubicSite) :
    HasDerivAt
      (fun eps : ℝ => Complex.im
        (gradP (complexLayerControl r
          (fun z => (u z : ℂ) + Complex.I * ((eps * v z : ℝ) : ℂ))) site 0 -
          (rotatingFrequencySquared : ℂ) *
            ((u (site 2) : ℂ) +
              Complex.I * ((eps * v (site 2) : ℝ) : ℂ))))
      (phaseLayerReal r u v (site 2)) 0 := by
  have hfun :
      (fun eps : ℝ => Complex.im
        (gradP (complexLayerControl r
          (fun z => (u z : ℂ) + Complex.I * ((eps * v z : ℝ) : ℂ))) site 0 -
          (rotatingFrequencySquared : ℂ) *
            ((u (site 2) : ℂ) +
              Complex.I * ((eps * v (site 2) : ℝ) : ℂ)))) =
      (fun eps : ℝ => eps * phaseLayerReal r u v (site 2) +
        eps ^ 3 * v (site 2) ^ 3) := by
    funext eps
    exact native_phase_force_expansion r u v eps site
  rw [hfun]
  convert ((hasDerivAt_id 0).mul_const (phaseLayerReal r u v (site 2))).add
    (((hasDerivAt_id 0).pow 3).mul_const (v (site 2) ^ 3)) using 1 <;>
    (try funext eps) <;> norm_num

def phaseLayerOperator (r u v : ℤ → ℝ) (z : ℤ) : ℂ :=
  (((r z ^ 2 + u z ^ 2 - rotatingFrequencySquared : ℝ) : ℂ) * (v z : ℂ)) +
    (12 / 361 : ℂ) * (r z : ℂ) *
      (2 * (r z * v z : ℂ) - (r (z + 1) * v (z + 1) : ℂ) -
        (r (z - 1) * v (z - 1) : ℂ))

/-- Global phase rotation supplies a zero vector of the formal phase
operator. The vector need not be square summable on the infinite lattice. -/
theorem phase_operator_background_zero (r u : ℤ → ℝ)
    (hprofile : RotatingProfileEquations r u) (z : ℤ) :
    phaseLayerOperator r u u z = 0 := by
  have h := (hprofile z).1
  unfold phaseLayerOperator rotatingFrequencySquared
  push_cast at h ⊢
  linear_combination h

/-- Exact two-site ground-state transform. Here q=r*u and w=v/u
where that ratio is defined. The sign of neighboring q values controls
the sign of the phase bond's relative-twist term. -/
theorem phase_bond_identity (q0 q1 w0 w1 : ℝ) :
    (q0 * w0 - q1 * w1) ^ 2 -
      q0 * (q0 - q1) * w0 ^ 2 -
      q1 * (q1 - q0) * w1 ^ 2 =
        q0 * q1 * (w0 - w1) ^ 2 := by
  ring

theorem phase_bond_nonnegative (q0 q1 w0 w1 : ℝ)
    (h : 0 ≤ q0 * q1) :
    0 ≤ (q0 * w0 - q1 * w1) ^ 2 -
      q0 * (q0 - q1) * w0 ^ 2 -
      q1 * (q1 - q0) * w1 ^ 2 := by
  rw [phase_bond_identity]
  exact mul_nonneg h (sq_nonneg _)

theorem phase_bond_negative (q0 q1 w0 w1 : ℝ)
    (h : q0 * q1 < 0) (hw : w0 ≠ w1) :
    (q0 * w0 - q1 * w1) ^ 2 -
      q0 * (q0 - q1) * w0 ^ 2 -
      q1 * (q1 - q0) * w1 ^ 2 < 0 := by
  rw [phase_bond_identity]
  exact mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))

def antisymmetricPhaseProbe (z : ℤ) : ℝ :=
  if z = 0 then -1 else if z = 1 then 1 else 0

def twoSitePhaseCurvature (r u : ℤ → ℝ) : ℝ :=
  antisymmetricPhaseProbe 0 * phaseLayerReal r u antisymmetricPhaseProbe 0 +
    antisymmetricPhaseProbe 1 * phaseLayerReal r u antisymmetricPhaseProbe 1

/-- A local phase twist across a sign-changing chi bond has this exact
quadratic coefficient. This identity uses the native force derivative,
not a fitted interface angle or a postulated Dirac mass. -/
theorem two_site_phase_curvature_formula (r u : ℤ → ℝ) (a b : ℝ)
    (hr0 : r 0 = -a) (hr1 : r 1 = a)
    (hu0 : u 0 = b) (hu1 : u 1 = b) :
    twoSitePhaseCurvature r u =
      2 * (a ^ 2 + b ^ 2 - rotatingFrequencySquared +
        (12 / 361) * a ^ 2) := by
  simp [twoSitePhaseCurvature, phaseLayerReal,
    antisymmetricPhaseProbe, hr0, hr1, hu0, hu1]
  ring

/-- If the next layer's area amplitude is below twice the central one,
the exact same-phase profile has a negative phase curvature direction.
This is conditional on existence of a profile with the stated symmetry. -/
theorem same_phase_bond_negative_curvature (r u : ℤ → ℝ)
    (hprofile : RotatingProfileEquations r u) (a b : ℝ)
    (hr0 : r 0 = -a) (hr1 : r 1 = a)
    (hu0 : u 0 = b) (hu1 : u 1 = b)
    (ha : 0 < a) (hb : 0 < b)
    (htail : r 2 * u 2 < 2 * a * b) :
    twoSitePhaseCurvature r u < 0 := by
  have h := (hprofile 1).1
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re] at hre
  simp [hr0, hr1, hu0, hu1] at hre
  simp [pow_two, Complex.mul_re] at hre
  rw [two_site_phase_curvature_formula r u a b hr0 hr1 hu0 hu1]
  unfold rotatingFrequencySquared
  nlinarith [mul_pos (show (0 : ℝ) < 12 / 361 * a by positivity)
    (show 0 < 2 * a * b - r 2 * u 2 by linarith)]

#print axioms complex_layer_matter_force
#print axioms phase_operator_background_zero
#print axioms phase_bond_identity
#print axioms phase_bond_nonnegative
#print axioms phase_bond_negative
#print axioms native_phase_force_expansion
#print axioms native_phase_force_derivative
#print axioms same_phase_bond_negative_curvature

end
end LeanLanglandDerivation
