"""Exact selected-level controls for fixed weighted planar covers."""

from fractions import Fraction as Q


def lam(cx, cy):
    return 40 - 16 * (cx + cy) - 8 * cx * cy


def row(cx, cy, cxy, cx2, cy2):
    base = lam(cx, cy)
    assert base == 40
    return (lam(cx, cy2) - base,
            lam(cxy, cy2) - base,
            lam(cx2, cy) - base)


def determinant(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


# (i,i), (i,-i), and (1, exp(i arccos(-2/3))). All lie on the
# real-momentum level-40 locus. The last y has cos(2ky)=-1/9.
samples = (
    row(Q(0), Q(0), Q(-1), Q(-1), Q(-1)),
    row(Q(0), Q(0), Q(1), Q(-1), Q(-1)),
    row(Q(1), Q(-2, 3), Q(-2, 3), Q(1), Q(-1, 9)),
)
assert samples == ((16, 24, 16), (16, 8, 16),
                   (Q(-40, 3), Q(320, 27), 0))
det = determinant(*samples)
assert det == Q(-10240, 3)

# The small Jacobian model w^2+uw+w=u^3+u^2 has one point at infinity.
affine = [(u, w) for u in range(2) for w in range(2)
          if (w*w + u*w + w - u*u*u - u*u) % 2 == 0]
assert len(affine) == 3
a2 = 2 + 1 - (len(affine) + 1)
assert a2 == -1
assert -1 + -1 != a2  # Two copies of the native full-turn sign.
assert 1j + (-1j) != a2  # Opposite quarter-wave translations.

print(f"selected-level cover rows: {samples}")
print(f"exact determinant: {det}")
print(f"E(F_2) affine={len(affine)}, total={len(affine)+1}, a_2={a2}")
print("full-turn two-route eigenvalue=-2; quarter-translation pair=0")
