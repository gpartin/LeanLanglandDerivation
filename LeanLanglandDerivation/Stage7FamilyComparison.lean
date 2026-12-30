import LeanLanglandDerivation.Stage4NearestNeighbor

/-! The two full planar families have different degeneration patterns even
though one selected member of each has the same Jacobian. -/
namespace LeanLanglandDerivation

def c19FamilyI (t : ℚ) : ℚ :=
  t^4-64*t^3+1264*t^2-9216*t+20736

def c19FamilyJ (t : ℚ) : ℚ :=
  -2*(t^2-32*t+144)*(t^4-64*t^3+1240*t^2-9216*t+20736)

def nearestFamilyI (c : ℚ) : ℚ := c^4-16*c^2+16
def nearestFamilyJ (c : ℚ) : ℚ :=
  -2*(c^2-8)*(c^4-16*c^2-8)

theorem c19_family_invariant_discriminant (t : ℚ) :
    4*(c19FamilyI t)^3-(c19FamilyJ t)^2 =
      6912*t^4*(t-36)*(t-12)^2*(t-4) := by
  unfold c19FamilyI c19FamilyJ
  ring

theorem nearest_family_invariant_discriminant (c : ℚ) :
    4*(nearestFamilyI c)^3-(nearestFamilyJ c)^2 =
      6912*c^2*(c-4)*(c+4) := by
  unfold nearestFamilyI nearestFamilyJ
  ring

theorem selected_invariants_match_by_scaling :
    c19FamilyI 16 = 256*nearestFamilyI (-1) ∧
      c19FamilyJ 16 = 4096*nearestFamilyJ (-1) := by
  norm_num [c19FamilyI,c19FamilyJ,nearestFamilyI,nearestFamilyJ]

#print axioms c19_family_invariant_discriminant
#print axioms nearest_family_invariant_discriminant
#print axioms selected_invariants_match_by_scaling

end LeanLanglandDerivation
