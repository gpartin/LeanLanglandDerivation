"""Exploratory full 12-real-component tangent at the occupied chi wall.

This evaluates the pinned C19 field gradients on the finite slab, including
all three complex components of both chi and psi. It tests the prerequisite
for a surface spinor; it does not identify the two Dirac copies or establish
an infinite-wall theorem. Numerical differentiation is used only for the
finite-dimensional Hessian check.
"""

import numpy as np
from scipy.linalg import eigh
import sys

from check_interface_tangent import R, U, W, solve, hessians


def wedge(c, p):
    return np.stack((c[:, 0]*p[:, 1]-c[:, 1]*p[:, 0],
                     c[:, 0]*p[:, 2]-c[:, 2]*p[:, 0],
                     c[:, 1]*p[:, 2]-c[:, 2]*p[:, 1]), axis=1)


def adj(c, w):
    bar = np.conj(c)
    return np.stack((-bar[:, 1]*w[:, 0]-bar[:, 2]*w[:, 1],
                     bar[:, 0]*w[:, 0]-bar[:, 2]*w[:, 2],
                     bar[:, 0]*w[:, 1]+bar[:, 1]*w[:, 2]), axis=1)


def gradient(psi, chi, left_psi, right_psi, left_chi, right_chi,
             kx=0.0, ky=0.0):
    cx, cy = np.cos(kx), np.cos(ky)
    a = 24-4*(cx+cy)-4*cx*cy
    b = 2+2*cx+2*cy

    def lap(f, left, right):
        return a*f-b*np.vstack((left[None, :], f[:-1])) \
            -b*np.vstack((f[1:], right[None, :]))

    area = wedge(chi, psi)
    area_lap = lap(area, wedge(left_chi[None, :], left_psi[None, :])[0],
                   wedge(right_chi[None, :], right_psi[None, :])[0])
    chi_lap = lap(chi, left_chi, right_chi)
    dp = np.sum(abs(psi)**2, axis=1)
    dc = np.sum(abs(chi)**2, axis=1)
    grad_p = (dp+dc)[:, None]*psi + (2/361)*adj(chi, area_lap)-W*psi
    grad_c = (dp+3*(dc-361)**5/19**8)[:, None]*chi \
        -(2/361)*adj(psi, area_lap)+2*chi_lap
    return grad_p, grad_c


def pack(psi, chi):
    return np.concatenate((psi.real.ravel(), psi.imag.ravel(),
                           chi.real.ravel(), chi.imag.ravel()))


def unpack(x, n):
    a, b, c, d = np.split(x, 4)
    return a.reshape(n, 3)+1j*b.reshape(n, 3), \
        c.reshape(n, 3)+1j*d.reshape(n, 3)


def main():
    layers = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    matter_sign = int(sys.argv[2]) if len(sys.argv) > 2 else -1
    if matter_sign not in (-1, 0, 1):
        raise ValueError("matter_sign must be -1, 0 (uniform bulk), or 1")
    if matter_sign == 0:
        r = np.full(2*layers, R)
        u = np.full(2*layers, U)
    else:
        r, u, err = solve(layers, matter_sign)
    n = len(r)
    psi = np.zeros((n, 3), complex)
    chi = np.zeros((n, 3), complex)
    psi[:, 0], chi[:, 2] = u, r
    left_p = np.array([(matter_sign or 1)*U, 0, 0], complex)
    right_p = np.array([U, 0, 0], complex)
    left_c = np.array([0, 0, (-R if matter_sign else R)], complex)
    right_c = np.array([0, 0, R], complex)
    x0 = pack(psi, chi)

    def force(x, kx=0.0):
        p, c = unpack(x, n)
        return pack(*gradient(p, c, left_p, right_p, left_c, right_c, kx))

    residual = np.max(abs(force(x0)))
    assert residual < 1e-7, residual
    eps = 1e-5
    jac = np.empty((len(x0), len(x0)))
    for i in range(len(x0)):
        delta = np.zeros_like(x0)
        delta[i] = eps
        jac[:, i] = (force(x0+delta)-force(x0-delta))/(2*eps)
    asym = np.max(abs(jac-jac.T))
    assert asym < 1e-5, asym

    # The restricted block is checked against the older independent code.
    indices = np.r_[6*n+np.arange(n)*3+2, np.arange(n)*3+0]
    if matter_sign:
        reduced, phase = hessians(r, u, matter_sign)
        block_error = np.max(abs(jac[np.ix_(indices, indices)]-reduced))
        assert block_error < 1e-5, block_error
        phase_indices = 3*n+np.arange(n)*3+0
        phase_error = np.max(abs(jac[np.ix_(phase_indices, phase_indices)]-phase))
        assert phase_error < 1e-5, phase_error
    else:
        block_error = phase_error = float("nan")

    # A transverse chi component does not vary the wedge at first order
    # around the axial-chi / axial-matter wall. Its native Hessian block is
    # therefore a scalar spring plus the local regulator/matter coefficient.
    transverse_indices = 6*n+np.arange(n)*3+0
    onsite = u*u+3*(r*r-361)**5/19**8
    predicted = np.diag(onsite+24)+np.diag([-12.]*(n-1), 1) \
        +np.diag([-12.]*(n-1), -1)
    transverse_error = np.max(abs(jac[np.ix_(transverse_indices,
                                              transverse_indices)]-predicted))
    assert transverse_error < 1e-5, transverse_error
    site = np.arange(n)-n/2+0.5
    trial = np.exp(-site**2/(2*3.0**2))
    trial_rayleigh = float(trial@predicted@trial/(trial@trial))
    if matter_sign:
        assert trial_rayleigh < 0

    eigenvalues, eigenvectors = eigh(jac)
    center = np.zeros(len(x0))
    for block in range(4):
        for layer in range(n//2-4, n//2+4):
            center[block*3*n+layer*3:block*3*n+layer*3+3] = 1
    fractions = np.sum((center[:, None]*eigenvectors)**2, axis=0)
    confined = [(float(ev), float(fr)) for ev, fr in zip(eigenvalues, fractions)
                if fr > 0.9]
    print(f"layers={n} matter_sign={matter_sign} residual={residual:.2g} "
          f"symmetry_error={asym:.2g} "
          f"old_block_error={block_error:.2g} phase_error={phase_error:.2g} "
          f"transverse_error={transverse_error:.2g} "
          f"gaussian_rayleigh={trial_rayleigh:.6f}")
    print(f"lowest_full={eigenvalues[:8].tolist()}")
    labels = [f"{field}.{part}.{axis}" for field, part in
              (("psi", "real"), ("psi", "imag"),
               ("chi", "real"), ("chi", "imag")) for axis in range(3)]
    for i in range(min(8, len(eigenvalues))):
        channel_weight = np.sum(eigenvectors[:, i].reshape(4, n, 3)**2,
                                axis=1).reshape(12)
        top = sorted(zip(labels, channel_weight), key=lambda item: -item[1])[:3]
        print(f"mode[{i}]={eigenvalues[i]:.9f} center8={fractions[i]:.4f} "
              f"channels={[(name, round(weight, 4)) for name, weight in top]}")
    print(f"center_confined_count={len(confined)} first={confined[:12]}")
    print("These are field-tangent levels, not identified Dirac copy modes.")


if __name__ == "__main__":
    main()
