import LeanLanglandDerivation.Stage3JacobianCover

/-! A separate square nearest-neighbor dispersion gives the same elliptic
curve. This construction is a specificity control, not native C19 dynamics. -/
namespace LeanLanglandDerivation

def nearestSymbol (cx cy : ℝ) : ℝ := 8-4*(cx+cy)

theorem nearest_prepared_mode : nearestSymbol 0 (-(1/2)) = 10 := by
  norm_num [nearestSymbol]

theorem nearest_level_ten_iff (u v : ℂ) :
    ((8:ℂ)-2*(u+u⁻¹+v+v⁻¹)=10) ↔
      1+u+u⁻¹+v+v⁻¹=0 := by
  constructor
  · intro h
    linear_combination (-1/2:ℂ)*h
  · intro h
    linear_combination (-2:ℂ)*h

def nearestLaurent (u v : ℚ) : Prop :=
  1+u+u⁻¹+v+v⁻¹=0

def nearestPolynomial (u v : ℚ) : ℚ :=
  u*v+u^2*v+u*v^2+u+v

theorem nearest_laurent_identity (u v : ℚ) (hu : u ≠ 0) (hv : v ≠ 0) :
    u*v*(1+u+u⁻¹+v+v⁻¹) = nearestPolynomial u v := by
  unfold nearestPolynomial
  field_simp [hu, hv]
  ring

def nearestX (u v : ℚ) : ℚ := -u*v
def nearestY (u v : ℚ) : ℚ := (nearestX u v-1)*u

def nearestElliptic (X Y : ℚ) : Prop :=
  Y^2+X*Y=X*(X-1)^2

/-- The transformation is an algebraic consequence of the Laurent level;
no modular coefficient enters its definition. -/
theorem nearest_transform_identity (u v : ℚ) :
    nearestY u v ^ 2 + nearestX u v * nearestY u v -
      nearestX u v*(nearestX u v-1)^2 =
      u*(u*v+1)*nearestPolynomial u v := by
  simp only [nearestY, nearestX, nearestPolynomial]
  ring

theorem nearest_to_elliptic (u v : ℚ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : nearestLaurent u v) :
    nearestElliptic (nearestX u v) (nearestY u v) := by
  have hp : nearestPolynomial u v = 0 := by
    rw [← nearest_laurent_identity u v hu hv]
    rw [show 1+u+u⁻¹+v+v⁻¹=0 from h]
    ring
  unfold nearestElliptic
  have e := nearest_transform_identity u v
  rw [hp, mul_zero] at e
  exact sub_eq_zero.mp e

theorem nearest_shift_to_minimal (X Y : ℚ) (h : nearestElliptic X Y) :
    minimalEquation (X-1) Y := by
  unfold nearestElliptic at h
  unfold minimalEquation
  linear_combination h

theorem nearest_rational_boundary_point : nearestElliptic 0 0 := by
  norm_num [nearestElliptic]

/-- A smooth-level rational point in the C19 algebraic spectral family.
It is not asserted to have unit-modulus (physical) momentum coordinates. -/
theorem c19_level46_rational_point : algebraicLevel (46:ℂ) 2 (-1) := by
  norm_num [algebraicLevel]

def nearestFamilyPolynomial (c u v : ℚ) : ℚ :=
  u^2*v+u*v^2+u+v-c*u*v

theorem nearest_family_boundary_point (c : ℚ) :
    nearestFamilyPolynomial c 0 0 = 0 := by
  simp [nearestFamilyPolynomial]

def nearestFamilyQuartic (c u : ℚ) : ℚ :=
  (u^2-c*u+1)^2-4*u^2

theorem nearest_family_quartic_factor (c u : ℚ) :
    nearestFamilyQuartic c u =
      (u^2-(c+2)*u+1)*(u^2-(c-2)*u+1) := by
  unfold nearestFamilyQuartic
  ring

theorem nearest_family_I (c : ℚ) :
    12-3*(-2*c)^2+(c^2-2)^2 = c^4-16*c^2+16 := by ring

theorem nearest_family_J (c : ℚ) :
    72*(c^2-2)+9*(-2*c)^2*(c^2-2)-
      54*(-2*c)^2-2*(c^2-2)^3 =
      -2*(c^2-8)*(c^4-16*c^2-8) := by ring

def nearestInverseU (X Y : ℚ) : ℚ := Y/(X-1)
def nearestInverseV (X Y : ℚ) : ℚ := -X*(X-1)/Y

theorem nearest_inverse_coordinates (X Y : ℚ)
    (hX : X ≠ 1) (hY : Y ≠ 0) :
    nearestX (nearestInverseU X Y) (nearestInverseV X Y) = X ∧
      nearestY (nearestInverseU X Y) (nearestInverseV X Y) = Y := by
  have hd : X-1 ≠ 0 := sub_ne_zero.mpr hX
  constructor
  · dsimp [nearestX,nearestInverseU,nearestInverseV]
    field_simp [hd,hY]
  · dsimp [nearestY,nearestX,nearestInverseU,nearestInverseV]
    field_simp [hd,hY]

theorem nearest_inverse_polynomial_identity (X Y : ℚ)
    (hX : X ≠ 1) (hY : Y ≠ 0) :
    Y*nearestPolynomial (nearestInverseU X Y) (nearestInverseV X Y) =
      -(Y^2+X*Y-X*(X-1)^2) := by
  unfold nearestPolynomial nearestInverseU nearestInverseV
  field_simp [hX, hY]
  ring

theorem nearest_inverse_on_domain (X Y : ℚ)
    (hX0 : X ≠ 0) (hX1 : X ≠ 1) (hY : Y ≠ 0)
    (h : nearestElliptic X Y) :
    nearestLaurent (nearestInverseU X Y) (nearestInverseV X Y) := by
  have hu : nearestInverseU X Y ≠ 0 := div_ne_zero hY (sub_ne_zero.mpr hX1)
  have hv : nearestInverseV X Y ≠ 0 := by
    unfold nearestInverseV
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hX0) (sub_ne_zero.mpr hX1)) hY
  have e := nearest_inverse_polynomial_identity X Y hX1 hY
  have hr : Y^2+X*Y-X*(X-1)^2 = 0 := sub_eq_zero.mpr h
  rw [hr,neg_zero] at e
  have hp : nearestPolynomial (nearestInverseU X Y) (nearestInverseV X Y) = 0 :=
    (mul_eq_zero.mp e).resolve_left hY
  rw [← nearest_laurent_identity _ _ hu hv] at hp
  unfold nearestLaurent
  exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hu hv)

#print axioms nearest_to_elliptic
#print axioms nearest_inverse_on_domain
#print axioms nearest_family_quartic_factor

end LeanLanglandDerivation
