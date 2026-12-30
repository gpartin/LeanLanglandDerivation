import LeanLanglandDerivation.Stage21ChiReturnScreen

/-! The full centered second update of the prepared launch, with its
spatial return isolated from the native nonlinear local force. -/

namespace LeanLanglandDerivation
open Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics LeanEinstein.V37Substrate
noncomputable section

private theorem neighbor_ne_source (d : C19Neighbor) :
    infiniteGeometry.neighbor productSource d ≠ productSource := by
  fin_cases d <;> decide

private theorem first_chi_neighbor_lap (x y : ℝ) (d : C19Neighbor) :
    lap (productLaunch x y).chi
        (infiniteGeometry.neighbor productSource d) 0 =
      -(c19Weight d : ℂ) * (x : ℂ) := by
  change scalarC19Laplacian infiniteGeometry
    (fun s => (productLaunch x y).chi s 0)
      (infiniteGeometry.neighbor productSource d) = _
  have hchi (s : CubicSite) : (productLaunch x y).chi s 0 =
      if s = productSource then (x : ℂ) else 0 := by
    simp [productLaunch]
  simp only [hchi]
  simp [scalarC19Laplacian, neighbor_ne_source,
    two_bond_back_to_source_iff]
  fin_cases d <;> norm_num [c19Weight, c19Reverse]

theorem first_chi_neighbor_step (h x y : ℝ) (d : C19Neighbor) :
    (next h (productLaunch x y) (productLaunch x y)).chi
      (infiniteGeometry.neighbor productSource d) 0 =
        2 * (h : ℂ) ^ 2 * (c19Weight d : ℂ) * (x : ℂ) := by
  simp only [next, advance]
  unfold gradC
  simp only [regulatorGradient, c3Add, c3ScaleReal, adj]
  rw [first_chi_neighbor_lap]
  simp [productLaunch, neighbor_ne_source]
  ring

theorem native_total_neighbor_weight :
    (∑ d : C19Neighbor, (c19Weight d : ℂ)) = 24 := by
  norm_num [c19Weight, Fin.sum_univ_succ]

theorem first_chi_neighbor_weighted_sum (h x y : ℝ) :
    (∑ d : C19Neighbor, (c19Weight d : ℂ) *
      (next h (productLaunch x y) (productLaunch x y)).chi
        (infiniteGeometry.neighbor productSource d) 0) =
      72 * (h : ℂ) ^ 2 * (x : ℂ) := by
  simp_rw [first_chi_neighbor_step]
  calc
    _ = ∑ d : C19Neighbor,
        ((c19Weight d : ℂ) * (c19Weight d : ℂ)) *
          (2 * (h : ℂ) ^ 2 * (x : ℂ)) := by
          apply Finset.sum_congr rfl
          intro d _
          ring
    _ = (∑ d : C19Neighbor,
        (c19Weight d : ℂ) * (c19Weight d : ℂ)) *
          (2 * (h : ℂ) ^ 2 * (x : ℂ)) := by rw [Finset.sum_mul]
    _ = 72 * (h : ℂ) ^ 2 * (x : ℂ) := by
          norm_num [c19Weight, Fin.sum_univ_succ]
          ring

def chiLocalForce (q : Field) (site : CubicSite) : ℂ :=
  (c3ScaleReal (density (q.psi site) +
      3 * (density (q.chi site) - 19 ^ 2) ^ 5 / 19 ^ 8)
      (q.chi site)) 0 -
    (c3ScaleReal (2 / 19 ^ 2)
      (adj (q.psi site) (areaLap q site))) 0

private theorem gradC_source_decompose (q : Field) :
    gradC q productSource 0 = chiLocalForce q productSource +
      2 * lap q.chi productSource 0 := by
  simp [gradC, regulatorGradient, chiLocalForce, c3Add, c3ScaleReal]
  ring

private theorem lap_source_decompose (q : Field) :
    lap q.chi productSource 0 =
      24 * q.chi productSource 0 -
        ∑ d : C19Neighbor, (c19Weight d : ℂ) *
          q.chi (infiniteGeometry.neighbor productSource d) 0 := by
  simp only [lap, scalarC19Laplacian]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, native_total_neighbor_weight]

/-- Exact source chi response after two full native time updates. The
`144 h⁴ x` term is the spatial two-bond return; `chiLocalForce` retains
all native on-site and psi/area coupling at the first evolved field. -/
theorem second_chi_source_response (h x y : ℝ) :
    let q0 := productLaunch x y
    let q1 := next h q0 q0
    let q2 := next h q0 q1
    q2.chi productSource 0 =
      (2 - 48 * (h : ℂ) ^ 2) * q1.chi productSource 0 -
        (x : ℂ) + 144 * (h : ℂ) ^ 4 * (x : ℂ) -
          (h : ℂ) ^ 2 * chiLocalForce q1 productSource := by
  let q0 := productLaunch x y
  let q1 := next h q0 q0
  change 2 * q1.chi productSource 0 - q0.chi productSource 0 -
      (h : ℂ) ^ 2 * gradC q1 productSource 0 =
      (2 - 48 * (h : ℂ) ^ 2) * q1.chi productSource 0 -
        (x : ℂ) + 144 * (h : ℂ) ^ 4 * (x : ℂ) -
          (h : ℂ) ^ 2 * chiLocalForce q1 productSource
  rw [gradC_source_decompose, lap_source_decompose]
  have hs : (∑ d : C19Neighbor, (c19Weight d : ℂ) *
      q1.chi (infiniteGeometry.neighbor productSource d) 0) =
        72 * (h : ℂ) ^ 2 * (x : ℂ) :=
    first_chi_neighbor_weighted_sum h x y
  rw [hs]
  have h0 : q0.chi productSource 0 = (x : ℂ) := by
    simp [q0, productLaunch]
  rw [h0]
  ring

#print axioms first_chi_neighbor_step
#print axioms native_total_neighbor_weight
#print axioms first_chi_neighbor_weighted_sum
#print axioms second_chi_source_response
end
end LeanLanglandDerivation
