import LeanLanglandDerivation.Stage20NativeWaveProduct

/-! The two-bond spatial return of the native chi spring's neighbor
transfer. This is an exact path calculation on the action's stencil,
not yet the full nonlinear two-step chi/psi evolution. -/

namespace LeanLanglandDerivation

open Stage1Native Stage1Native.SharedAction
open LeanEinstein.V37Substrate

noncomputable section

def chiNeighborTransfer (f : CubicSite → ℂ) (site : CubicSite) : ℂ :=
  ∑ d : C19Neighbor, (c19Weight d : ℂ) *
    f (infiniteGeometry.neighbor site d)

def chiSourceDelta (a : ℂ) (site : CubicSite) : ℂ :=
  if site = productSource then a else 0

private theorem two_bond_back_to_source_iff (d e : C19Neighbor) :
    infiniteGeometry.neighbor
        (infiniteGeometry.neighbor productSource d) e = productSource ↔
      e = c19Reverse d := by
  fin_cases d <;> fin_cases e <;> decide

private theorem chi_neighbor_of_delta (a : ℂ) (d : C19Neighbor) :
    chiNeighborTransfer (chiSourceDelta a)
        (infiniteGeometry.neighbor productSource d) =
      (c19Weight (c19Reverse d) : ℂ) * a := by
  unfold chiNeighborTransfer chiSourceDelta
  simp [two_bond_back_to_source_iff]

/-- An outbound neighbor transfer followed by an inbound transfer has
36 units of weighted path response at the starting site. -/
theorem chi_neighbor_two_bond_return (a : ℂ) :
    chiNeighborTransfer (chiNeighborTransfer (chiSourceDelta a))
        productSource = 36 * a := by
  change (∑ d : C19Neighbor, (c19Weight d : ℂ) *
      chiNeighborTransfer (chiSourceDelta a)
        (infiniteGeometry.neighbor productSource d)) = 36 * a
  simp_rw [chi_neighbor_of_delta]
  have hw (d : C19Neighbor) : c19Weight (c19Reverse d) = c19Weight d := by
    fin_cases d <;> norm_num [c19Weight, c19Reverse]
  simp_rw [hw]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  have hs : (∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Weight d : ℂ)) = 36 := by
    norm_num [c19Weight, Fin.sum_univ_succ]
  rw [hs]

#print axioms chi_neighbor_two_bond_return

end

end LeanLanglandDerivation
