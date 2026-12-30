"""Test chi response to the native transverse matter tangent.

The dressing solves (J_cc + omega² I) dchi = -J_cp dpsi, where omega² is the
bare matter Rayleigh stiffness from the same action-derived tangent.
This is a diagnostic Schur complement, not a native invariant sector.
"""

import argparse

import numpy as np
from scipy.sparse.linalg import LinearOperator, gmres

from check_live_core_tangent import linear_force, real_inner
from live_core_native import profiles


def run(side):
    index, r, c, p, kp, kc, residual = profiles(side)
    q = np.zeros((2, *index.shape, 3), complex)
    q[0, ..., 0], q[0, ..., 2] = c[index], r[index]
    q[1, ..., 1] = p[index]
    empty = np.zeros_like(q)
    shape = q[0].shape
    size = q[0].size

    def pack(z):
        return np.r_[z.real.ravel(), z.imag.ravel()]

    def unpack(v):
        return (v[:size] + 1j * v[size:]).reshape(shape)

    def chi_block(v):
        perturbation = empty.copy()
        perturbation[0] = unpack(v)
        return pack(linear_force(q, perturbation)[0])

    print(f"side={side} profile_residual={residual:.3e} chi_real_dimension={2*size}")

    dressed = []
    for component in (0, 2):
        for factor in (1, 1j):
            seed = empty.copy()
            seed[1, ..., component] = factor * p[index]
            seed /= np.sqrt(real_inner(seed, seed))
            bare_response = linear_force(q, seed)
            omega2 = -real_inner(seed, bare_response)
            source = -pack(bare_response[0])
            shifted = LinearOperator((2 * size, 2 * size),
                matvec=lambda v: chi_block(v) + omega2 * v, dtype=float)
            answer, status = gmres(shifted, source, restart=80,
                                   maxiter=20, rtol=1e-9, atol=0)
            dressed_seed = seed.copy()
            dressed_seed[0] = unpack(answer)
            defect = linear_force(q, dressed_seed) + omega2 * dressed_seed
            chi_error = np.linalg.norm(defect[0])
            source_norm = np.linalg.norm(source)
            print(f"psi={component}{'I' if factor == 1j else 'R'} omega2={omega2:.9g} gmres_status={status} chi_source={source_norm:.9g} chi_eigen_defect={chi_error:.9g} matter_eigen_defect={np.linalg.norm(defect[1]):.9g} chi_dressing={np.linalg.norm(dressed_seed[0]):.9g}")
            dressed.append(dressed_seed)

    # Test whether the four action-derived dressed launch axes close.
    orthogonal = []
    current = dressed
    for depth in range(5):
        for candidate in current:
            remainder = candidate.copy()
            for _ in range(2):
                for axis in orthogonal:
                    remainder -= real_inner(axis, remainder) * axis
            length = np.sqrt(real_inner(remainder, remainder))
            if length > 1e-8:
                orthogonal.append(remainder / length)
        print(f"dressed_krylov_depth={depth} real_rank={len(orthogonal)}")
        current = [linear_force(q, vector) for vector in current]
        current = [vector / np.sqrt(real_inner(vector, vector)) for vector in current]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--side", type=int, default=8)
    run(parser.parse_args().side)
