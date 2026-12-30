import LeanLanglandDerivation.Stage19ClockArithmeticControl
import C19Core.Extensions.InfiniteDynamics

/-! First native wave-product handoff, with no fitted force. The initial
fields are prepared; the update and C19 face weight come from pinned
C19Core. This establishes the first multiplication stage, not a scalable
arithmetic circuit or a prime-indexed symmetry. -/

namespace LeanLanglandDerivation

open LeanDirac Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics

noncomputable section

def productSource : CubicSite := fun _ => 0
def productReceiver : CubicSite := fun axis => if axis = 0 then 1 else 0

def productLaunch (x y : ℝ) : Field where
  psi := fun site j => if site = productSource ∧ j = 2 then (y : ℂ) else 0
  chi := fun site j =>
    (if j = 2 then (19 : ℂ) else 0) +
      (if site = productSource ∧ j = 0 then (x : ℂ) else 0)

private theorem receiver_ne_source : productReceiver ≠ productSource := by
  decide

private theorem receiver_neighbor_source_iff
    (d : LeanEinstein.V37Substrate.C19Neighbor) :
    infiniteGeometry.neighbor productReceiver d = productSource ↔ d = 1 := by
  fin_cases d <;> decide

private theorem product_launch_area (x y : ℝ) (site : CubicSite) :
    W (productLaunch x y) site 1 =
      if site = productSource then ((x * y : ℝ) : ℂ) else 0 := by
  by_cases hs : site = productSource
  · subst site
    simp [W, productLaunch, LeanEinstein.V37Substrate.wedge]
  · simp [W, productLaunch, LeanEinstein.V37Substrate.wedge, hs]

private theorem product_receiver_area_lap (x y : ℝ) :
    areaLap (productLaunch x y) productReceiver 1 =
      -2 * ((x * y : ℝ) : ℂ) := by
  change scalarC19Laplacian infiniteGeometry
    (fun site => W (productLaunch x y) site 1) productReceiver = _
  simp only [product_launch_area]
  simp [scalarC19Laplacian, receiver_ne_source,
    receiver_neighbor_source_iff,
    LeanEinstein.V37Substrate.c19Weight]

private theorem product_launch_chi0 (x y : ℝ) (site : CubicSite) :
    (productLaunch x y).chi site 0 =
      if site = productSource then (x : ℂ) else 0 := by
  simp [productLaunch]

private theorem product_receiver_chi_lap (x y : ℝ) :
    lap (productLaunch x y).chi productReceiver 0 = -2 * (x : ℂ) := by
  change scalarC19Laplacian infiniteGeometry
    (fun site => (productLaunch x y).chi site 0) productReceiver = _
  simp only [product_launch_chi0]
  simp [scalarC19Laplacian, receiver_ne_source,
    receiver_neighbor_source_iff,
    LeanEinstein.V37Substrate.c19Weight]

/-- The same explicit launch sends a chi displacement toward the face
receiver through the native spring. This is an outward leg, not yet a
closed return path. -/
theorem native_chi_face_gradient (x y : ℝ) :
    gradC (productLaunch x y) productReceiver 0 = -4 * (x : ℂ) := by
  unfold gradC
  simp only [regulatorGradient, c3Add, c3ScaleReal, adj]
  rw [product_receiver_chi_lap]
  simp [productLaunch, receiver_ne_source]
  ring

theorem native_chi_face_step (h x y : ℝ) :
    (next h (productLaunch x y) (productLaunch x y)).chi productReceiver 0 =
      4 * (h : ℂ) ^ 2 * (x : ℂ) := by
  simp only [next, advance]
  rw [native_chi_face_gradient]
  simp [productLaunch, receiver_ne_source]
  ring

/-- Fixed two-bond reversal weight for the native 6 face and 12 edge
directions. This is a geometric path sum, not a Hecke coefficient. -/
theorem c19_reverse_path_weight_square_sum :
    (∑ d : LeanEinstein.V37Substrate.C19Neighbor,
      LeanEinstein.V37Substrate.c19Weight d ^ 2) = 36 := by
  norm_num [LeanEinstein.V37Substrate.c19Weight, Fin.sum_univ_succ]

/-- The exact pinned-action matter gradient at a face neighbor contains
the signed bilinear term. Its coefficient uses the native face weight 2. -/
theorem native_first_product_gradient (x y : ℝ) :
    gradP (productLaunch x y) productReceiver 0 =
      (4 / 19 : ℂ) * (x : ℂ) * (y : ℂ) := by
  unfold gradP
  simp only [matterGradient, c3Add, c3ScaleReal, adj]
  rw [product_receiver_area_lap]
  norm_num [productLaunch, receiver_ne_source, starRingEnd_apply, star_natCast]
  ring

/-- From equal initial Cauchy layers, one freely evolving update puts
`-4 h² xy / 19` in the previously empty receiver Psi component. -/
theorem native_first_product_step (h x y : ℝ) :
    (next h (productLaunch x y) (productLaunch x y)).psi productReceiver 0 =
      -(4 / 19 : ℂ) * (h : ℂ) ^ 2 * (x : ℂ) * (y : ℂ) := by
  simp only [next, advance]
  rw [native_first_product_gradient]
  simp [productLaunch, receiver_ne_source]
  ring

/-- Pointwise multiplication of two exact lattice characters adds their
momenta. This is the Fourier bookkeeping for a bilinear native term. -/
theorem cubic_character_product (k l : LatticeMomentum)
    (site : InfiniteCubicSite) :
    cubicLatticeCharacter k site * cubicLatticeCharacter l site =
      cubicLatticeCharacter (fun axis => k axis + l axis) site := by
  have phase : latticePhase (fun axis => k axis + l axis) site =
      latticePhase k site + latticePhase l site := by
    simp only [latticePhase, add_mul, Finset.sum_add_distrib]
  simp only [cubicLatticeCharacter, phase, Complex.ofReal_add, mul_add,
    Complex.exp_add]

/-- Repeating the same pointwise product `n` times gives the `n`th
harmonic. The integer index is externally chosen; the action does not
select primes. -/
theorem cubic_character_power (k : LatticeMomentum)
    (site : InfiniteCubicSite) (n : ℕ) :
    cubicLatticeCharacter k site ^ n =
      cubicLatticeCharacter (fun axis => (n : ℝ) * k axis) site := by
  have phase : latticePhase (fun axis => (n : ℝ) * k axis) site =
      (n : ℝ) * latticePhase k site := by
    simp only [latticePhase, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro axis _
    ring
  simp only [cubicLatticeCharacter, phase, Complex.ofReal_mul,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Doubling the prepared planar quarter-wave character changes the exact
C19 transport level from 40 to 64. A raw bilinear product is therefore
not level-preserving on this mode. -/
theorem quarter_character_product_changes_level :
    torusTransport Complex.I Complex.I = 40 ∧
      torusTransport (Complex.I * Complex.I) (Complex.I * Complex.I) = 64 ∧
      torusTransport Complex.I Complex.I ≠
        torusTransport (Complex.I * Complex.I) (Complex.I * Complex.I) := by
  have h40 := quarter_transport_value
  have h64 : torusTransport (Complex.I * Complex.I)
      (Complex.I * Complex.I) = 64 := by
    simpa only [pow_two] using middle_covering_transport_value
  exact ⟨h40, h64, by rw [h40, h64]; norm_num⟩

#print axioms native_first_product_gradient
#print axioms native_first_product_step
#print axioms native_chi_face_gradient
#print axioms native_chi_face_step
#print axioms c19_reverse_path_weight_square_sum
#print axioms cubic_character_product
#print axioms cubic_character_power
#print axioms quarter_character_product_changes_level

end

end LeanLanglandDerivation
