"""Probe nonradial modes of the action-derived transverse core tangent.

The odd parity sector has chi component 1 and matter components 0,2.
This matrix-free finite periodic-box calculation looks for localized
degenerate modes that could carry the two-channel free Dirac readout.
"""

import argparse

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

from check_live_core_tangent import lap, linear_force
from live_core_native import profiles


def run(side, modes):
    index, r, c, p, kp, kc, residual = profiles(side)
    q = np.zeros((2, *index.shape, 3), complex)
    q[0, ..., 0], q[0, ..., 2] = c[index], r[index]
    q[1, ..., 1] = p[index]
    count = index.size
    dimension = 6 * count

    def unpack(v):
        z = v[:3*count] + 1j * v[3*count:]
        return z.reshape((3, *index.shape))

    def pack(z):
        return np.r_[z.real.ravel(), z.imag.ravel()]

    def matvec(v):
        z = unpack(v)
        perturbation = np.zeros_like(q)
        perturbation[0, ..., 1] = z[0]
        perturbation[1, ..., 0] = z[1]
        perturbation[1, ..., 2] = z[2]
        response = linear_force(q, perturbation)
        return pack(np.stack((response[0, ..., 1], response[1, ..., 0],
                              response[1, ..., 2])))

    operator = LinearOperator((dimension, dimension), matvec=matvec,
                              dtype=float)
    rng = np.random.default_rng(3919)
    a, b = rng.normal(size=(2, dimension))
    symmetry_defect = abs(np.dot(a, matvec(b)) - np.dot(matvec(a), b))
    symmetry_defect /= np.linalg.norm(a) * np.linalg.norm(b)
    background_area_lap = lap(np.cross(q[0], q[1]))[0, 0, 0] / 361
    values, vectors = eigsh(operator, k=modes, which="SA", tol=1e-8)
    print(f"side={side} real_dimension={dimension} profile_residual={residual:.3e}")
    print(f"symmetry_defect={symmetry_defect:.3e}")
    print(f"core_area_lap_0={background_area_lap[0]:.9g} "
          f"core_area_lap_2={background_area_lap[2]:.9g}")
    for channel in range(3):
        seed = np.zeros((3, *index.shape), complex)
        seed[channel, 0, 0, 0] = 1
        v = pack(seed)
        iv = pack(1j * seed)
        jv = matvec(v)
        defect = matvec(iv) - pack(1j * unpack(jv))
        print(f"channel={('chi1', 'psi0', 'psi2')[channel]} "
              f"complex_linearity_defect={np.linalg.norm(defect):.9g} "
              f"relative_defect={np.linalg.norm(defect)/np.linalg.norm(jv):.9g}")
    for eigenvalue, vector in zip(values, vectors.T):
        eigen_residual = np.linalg.norm(matvec(vector) - eigenvalue * vector)
        z = unpack(vector)
        phase_vector = pack(1j * z)
        phase_eigen_residual = np.linalg.norm(
            matvec(phase_vector) - eigenvalue * phase_vector)
        total = np.sum(abs(z) ** 2)
        core = np.sum(abs(z[:, 0, 0, 0]) ** 2) / total
        chi = np.sum(abs(z[0]) ** 2) / total
        print(f"eigenvalue={eigenvalue:.9g} core_share={core:.6g} "
              f"chi_share={chi:.6g} eigen_residual={eigen_residual:.3e} "
              f"phase_eigen_residual={phase_eigen_residual:.3e}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--side", type=int, default=8)
    parser.add_argument("--modes", type=int, default=20)
    args = parser.parse_args()
    run(args.side, args.modes)
