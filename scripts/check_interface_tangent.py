"""Exploratory finite-slab rotating-frame Hessian; not an infinite-mode proof.

Run: python scripts/check_interface_tangent.py
Requires NumPy and SciPy. Both sign sectors solve the same native layer
equations. The Hessian is for the axial chi / complex matter ansatz only.
"""

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import root


R, U = 19 / 2, 513 / 32
W, C = 355585 / 1024, 12 / 361


def solve(layers, matter_sign):
    def residual(values):
        r = np.r_[-values[0], values[:layers], R]
        u = np.r_[matter_sign * values[layers], values[layers:], U]
        q = r * u
        dr = 2 * r[1:-1] - r[:-2] - r[2:]
        dq = 2 * q[1:-1] - q[:-2] - q[2:]
        return np.r_[
            (u[1:-1] ** 2 + 3 * (r[1:-1] ** 2 - 361) ** 5 / 19**8)
            * r[1:-1] + C * u[1:-1] * dq + 12 * dr,
            (r[1:-1] ** 2 + u[1:-1] ** 2 - W) * u[1:-1]
            + C * r[1:-1] * dq,
        ]

    z = np.arange(1, layers + 1) - 0.5
    seed_u = np.full_like(z, U) if matter_sign == 1 else U * np.tanh(z / 0.4)
    seed = np.r_[R * np.tanh(z / 0.4), seed_u]
    found = root(residual, seed, tol=1e-10)
    error = np.max(np.abs(residual(found.x)))
    if not found.success or error > 1e-7:
        raise RuntimeError(f"finite-slab solve failed: {error}")
    rp, up = found.x[:layers], found.x[layers:]
    r = np.r_[-rp[::-1], rp]
    u = np.r_[matter_sign * up[::-1], up]
    return r, u, error


def hessians(r, u, matter_sign, kx=0.0, ky=0.0):
    """Axial tangent with exact in-plane C19 Fourier factors A(k), B(k)."""
    n = len(r)
    cx, cy = np.cos(kx), np.cos(ky)
    a_stencil = 24 - 4 * (cx + cy) - 4 * cx * cy
    b_stencil = 2 + 2 * cx + 2 * cy
    area_coeff = 2 / 361
    q = r * u
    rb = np.r_[-R, r, R]
    ub = np.r_[matter_sign * U, u, U]
    dq = 2 * q - rb[:-2] * ub[:-2] - rb[2:] * ub[2:]
    coupled = np.zeros((2 * n, 2 * n))
    phase = np.zeros((n, n))
    for i in range(n):
        coupled[i, i] = (
            u[i] ** 2 + 3 * (r[i] ** 2 - 361) ** 5 / 19**8
            + 30 * r[i] ** 2 * (r[i] ** 2 - 361) ** 4 / 19**8
            + area_coeff * u[i] ** 2 * a_stencil + 2 * a_stencil
        )
        coupled[n + i, n + i] = (
            r[i] ** 2 + 3 * u[i] ** 2 - W
            + area_coeff * r[i] ** 2 * a_stencil
        )
        coupled[i, n + i] = coupled[n + i, i] = (
            2 * r[i] * u[i] + C * dq[i]
            + area_coeff * r[i] * u[i] * a_stencil
        )
        phase[i, i] = (
            r[i] ** 2 + u[i] ** 2 - W
            + area_coeff * r[i] ** 2 * a_stencil
        )
        for j in (i - 1, i + 1):
            if 0 <= j < n:
                coupled[i, j] = -area_coeff * b_stencil * u[i] * u[j] - 2 * b_stencil
                coupled[n + i, n + j] = -area_coeff * b_stencil * r[i] * r[j]
                coupled[i, n + j] = coupled[n + j, i] = -area_coeff * b_stencil * u[i] * r[j]
                phase[i, j] = -area_coeff * b_stencil * r[i] * r[j]
    assert np.max(np.abs(coupled - coupled.T)) < 1e-10
    assert np.max(np.abs(phase - phase.T)) < 1e-10
    return coupled, phase


def main():
    for sign, label in ((1, "same phase"), (-1, "opposite phase")):
        r, u, error = solve(40, sign)
        coupled, phase = hessians(r, u, sign)
        for name, operator in (("amplitude/chi", coupled), ("phase", phase)):
            eigenvalues, vectors = eigh(operator, subset_by_index=[0, 2])
            n = len(r)
            weights = vectors[:n, 0] ** 2
            if name == "amplitude/chi":
                weights += vectors[n:, 0] ** 2
            center_weight = np.sum(weights[n // 2 - 4:n // 2 + 4])
            print(
                f"{label}: {name}: residual={error:.2g} "
                f"chi_first={r[n//2]:.6f} psi_first={u[n//2]:.6f} "
                f"lowest={eigenvalues[0]:.6f} center8={center_weight:.4f}"
            )
        if sign == -1:
            for kx in (0.0, 0.1, 0.2):
                h, _ = hessians(r, u, sign, kx=kx)
                eig, vectors = eigh(h)
                n = len(r)
                prob = vectors[:n] ** 2 + vectors[n:] ** 2
                center = np.sum(prob[n // 2 - 4:n // 2 + 4], axis=0)
                candidates = [float(eig[i]) for i in range(len(eig)) if center[i] > 0.9]
                print(f"opposite phase: kx={kx:.1f} confined axial levels={candidates[:4]}")


if __name__ == "__main__":
    main()
