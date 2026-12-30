"""Independent exact-arithmetic check of the pinned C19 two-step launch.

The fields in this prepared test are real, so conjugation is the identity.
Only sites within one native bond of the source are needed to compute the
second step at the source. This script checks the full chi/psi gradient,
including the on-site sextic regulator and area Laplacian.
"""

import sympy as sp

OFFSETS = [
    (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0),
    (0, 0, 1), (0, 0, -1),
    (-1, -1, 0), (-1, 1, 0), (1, -1, 0), (1, 1, 0),
    (-1, 0, -1), (-1, 0, 1), (1, 0, -1), (1, 0, 1),
    (0, -1, -1), (0, -1, 1), (0, 1, -1), (0, 1, 1),
]
WEIGHTS = [2] * 6 + [1] * 12
ORIGIN = (0, 0, 0)
ZERO = sp.Integer(0)
NINETEEN = sp.Integer(19)


def add_site(s, d):
    return tuple(a + b for a, b in zip(s, d))


def wedge(c, p):
    return (c[0] * p[1] - c[1] * p[0],
            c[0] * p[2] - c[2] * p[0],
            c[1] * p[2] - c[2] * p[1])


def adj(c, w):
    return (-c[1] * w[0] - c[2] * w[1],
            c[0] * w[0] - c[2] * w[2],
            c[0] * w[1] + c[1] * w[2])


def density(v):
    return sum(a * a for a in v)


def lap(field, site):
    center = field(site)
    return tuple(sum(weight * (center[j] - field(add_site(site, d))[j])
                     for d, weight in zip(OFFSETS, WEIGHTS))
                 for j in range(3))


def gradients(psi, chi, site):
    p, c = psi(site), chi(site)
    area = lap(lambda s: wedge(chi(s), psi(s)), site)
    chi_lap = lap(chi, site)
    p_adj = adj(c, area)
    c_adj = adj(p, area)
    p_scale = density(c) + density(p)
    c_scale = density(p) + 3 * (density(c) - 19**2)**5 / 19**8
    grad_p = tuple(p_scale * p[j] + sp.Rational(2, 19**2) * p_adj[j]
                   for j in range(3))
    grad_c = tuple(c_scale * c[j] - sp.Rational(2, 19**2) * c_adj[j]
                   + 2 * chi_lap[j] for j in range(3))
    return grad_p, grad_c


def check(x, y, h):
    def psi0(site):
        return (ZERO, ZERO, y if site == ORIGIN else ZERO)

    def chi0(site):
        return (x if site == ORIGIN else ZERO, ZERO, NINETEEN)

    sites = [ORIGIN] + [add_site(ORIGIN, d) for d in OFFSETS]
    first = {}
    for site in sites:
        gp, gc = gradients(psi0, chi0, site)
        first[site] = (
            tuple(psi0(site)[j] - h*h*gp[j] for j in range(3)),
            tuple(chi0(site)[j] - h*h*gc[j] for j in range(3)),
        )

    psi1 = lambda s: first[s][0]
    chi1 = lambda s: first[s][1]
    A, B = chi1(ORIGIN)[0], chi1(ORIGIN)[2]
    C, D = psi1(ORIGIN)[0], psi1(ORIGIN)[2]
    assert sp.simplify(A - (x - h*h*(48*x + sp.Rational(409, 361)*x*y*y
                                      + 3*x**11/19**8))) == 0
    assert sp.simplify(B - (19 - h*h*(19*y*y + 3*x**10/19**7))) == 0
    assert sp.simplify(C - sp.Rational(48, 19)*h*h*x*y) == 0
    assert sp.simplify(D - (y - h*h*y*(361 + y*y
                                       + sp.Rational(409, 361)*x*x))) == 0

    weighted_chi = sum(w * chi1(add_site(ORIGIN, d))[0]
                       for d, w in zip(OFFSETS, WEIGHTS))
    weighted_area = sum(w * wedge(chi1(add_site(ORIGIN, d)),
                                       psi1(add_site(ORIGIN, d)))[1]
                        for d, w in zip(OFFSETS, WEIGHTS))
    assert sp.simplify(weighted_chi - 72*h*h*x) == 0
    assert sp.simplify(weighted_area - 72*h*h*x*y) == 0

    _, gc1 = gradients(psi1, chi1, ORIGIN)
    direct = 2*A - x - h*h*gc1[0]
    G = 24*(A*D - B*C) - 72*h*h*x*y
    local = (C*C + D*D + 3*(A*A + B*B - 361)**5/19**8)*A \
        + sp.Rational(2, 361)*D*G
    formula = (2 - 48*h*h)*A - x + 144*h**4*x - h*h*local
    assert sp.simplify(direct - formula) == 0
    return A, B, C, D, direct


if __name__ == "__main__":
    for x, y, h in [(sp.Rational(1), sp.Rational(1), sp.Rational(1, 20)),
                    (sp.Rational(2), sp.Rational(3), sp.Rational(1, 30)),
                    (sp.Rational(1), sp.Rational(0), sp.Rational(1, 20))]:
        A, B, C, D, result = check(x, y, h)
        print(f"x={x} y={y} h={h}: first chi0={A}, psi0={C}, "
              f"two-step chi0≈{sp.N(result, 12)}")
    print("exact rational two-step checks passed")
