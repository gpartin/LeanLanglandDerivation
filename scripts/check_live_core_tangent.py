"""Full real-linear V3.7 tangent and rotating-frame closure on a live core.

The tangent differentiates the exact force in live_core_native.py.
The tested finite-dimensional input sector is the native two transverse
matter positions and their prior-layer values with the prepared core
profile. It is a necessary control on a literal free-vacuum readout,
not an exhaustive search over all dressed spinor embeddings.
"""

import argparse

import numpy as np

from live_core_native import OFFSETS, full_force, profiles, turn, well


def lap(field):
    return 2 * sum(weight * (field - np.roll(field, offset, axis=(0, 1, 2)))
                   for offset, weight in OFFSETS)


def linear_force(fields, variation):
    chi, psi = fields
    dchi, dpsi = variation
    yc = np.sum(abs(chi) ** 2, axis=-1, keepdims=True)
    yp = np.sum(abs(psi) ** 2, axis=-1, keepdims=True)
    dyc = 2 * np.real(np.sum(chi.conj() * dchi, axis=-1, keepdims=True))
    dyp = 2 * np.real(np.sum(psi.conj() * dpsi, axis=-1, keepdims=True))
    area = lap(np.cross(chi, psi)) / 361
    darea = lap(np.cross(dchi, psi) + np.cross(chi, dpsi)) / 361
    well_prime = 15 * (yc - 361) ** 4 / 19 ** 8
    return np.array([
        -(dyp + well_prime * dyc) * chi - (yp + well(yc)) * dchi
        - lap(dchi) - np.cross(dpsi.conj(), area)
        - np.cross(psi.conj(), darea),
        -(dyc + dyp) * psi - (yc + yp) * dpsi
        - np.cross(darea, chi.conj()) - np.cross(area, dchi.conj()),
    ])


def frame(kp, kc, h):
    zc = turn(kc, h)
    zp = turn(kp, h).conjugate()
    phase = np.ones((2, 1, 1, 1, 3), complex)
    phase[0, 0, 0, 0] = [zc, 1, 1]
    phase[1, 0, 0, 0] = [zc * zp, zp, zp]
    return phase


def real_inner(a, b):
    return float(np.vdot(a.ravel(), b.ravel()).real)


def run(side):
    index, r, c, p, kp, kc, residual = profiles(side)
    h = 1 / (8 * np.sqrt(max(kp, kc)))
    q = np.zeros((2, *index.shape, 3), complex)
    q[0, ..., 0], q[0, ..., 2] = c[index], r[index]
    q[1, ..., 1] = p[index]
    phase = frame(kp, kc, h)
    rng = np.random.default_rng(1926)
    direction = rng.standard_normal(q.shape) + 1j * rng.standard_normal(q.shape)
    direction /= np.linalg.norm(direction)
    eps = 1e-4
    finite = (full_force(q + eps * direction) -
              full_force(q - eps * direction)) / (2 * eps)
    tangent = linear_force(q, direction)
    derivative_error = np.linalg.norm(finite - tangent) / np.linalg.norm(tangent)
    equivariance_error = np.linalg.norm(full_force(phase * q) -
                                        phase * full_force(q)) / np.linalg.norm(full_force(q))
    tangent_covariance_error = np.linalg.norm(
        linear_force(phase * q, phase * direction) -
        phase * linear_force(q, direction)) / np.linalg.norm(tangent)
    expected = np.zeros_like(q)
    expected[0, ..., 0] = -kc * q[0, ..., 0]
    expected[1, ..., 1] = -kp * q[1, ..., 1]
    background_error = np.linalg.norm(full_force(q) - expected) / np.linalg.norm(expected)
    print(f"side={side} h={h:.9g} profile_residual={residual:.3e}")
    print(f"force_background_error={background_error:.3e} derivative_error={derivative_error:.3e} force_equivariance_error={equivariance_error:.3e} tangent_equivariance_error={tangent_covariance_error:.3e}")

    # The candidate's matter-only launch space has two complex transverse
    # coordinates, each with a current and previous layer: eight real axes.
    # The first check of invariance can use current-layer axes alone, since
    # previous-layer axes map back into that space under the two-step update.
    basis = []
    for component in (0, 2):
        for factor in (1, 1j):
            vector = np.zeros_like(q)
            vector[1, ..., component] = factor * p[index]
            vector /= np.sqrt(real_inner(vector, vector))
            basis.append(vector)

    for component, factor, vector in zip((0, 0, 2, 2), (1, 1j, 1, 1j), basis):
        response = linear_force(q, vector)
        stiffness = -real_inner(vector, response)
        projection = sum(real_inner(b, response) * b for b in basis)
        residual_vector = response - projection
        print(f"input=psi{component}{'I' if factor == 1j else 'R'} projected_stiffness={stiffness:.9g} tangent_outside_norm={np.linalg.norm(residual_vector):.9g} chi_outside_norm={np.linalg.norm(response[0]):.9g} occupied_psi_outside_norm={np.linalg.norm(response[1, ..., 1]):.9g}")

    # Real Krylov closure is a necessary test for any invariant dressed
    # sector containing the literal transverse launch directions. The
    # QR tolerance is reported; this is a numerical, finite-box rank test.
    orthogonal = []
    current = basis
    tolerance = 1e-9
    for depth in range(5):
        for candidate in current:
            remainder = candidate.copy()
            for _ in range(2):
                for axis in orthogonal:
                    remainder -= real_inner(axis, remainder) * axis
            length = np.sqrt(real_inner(remainder, remainder))
            if length > tolerance:
                orthogonal.append(remainder / length)
        print(f"krylov_depth={depth} real_rank={len(orthogonal)} tolerance={tolerance:g}")
        current = [linear_force(q, vector) for vector in current]
        current = [vector / np.sqrt(real_inner(vector, vector)) for vector in current]

    # In the rotating frame the exact linearized centered update is
    # R v_next = (2 I + h² J) v_now - R⁻¹ v_old.
    now, old = basis[0], np.zeros_like(q)
    predicted = ((2 * now + h * h * linear_force(q, now)) / phase -
                 old / phase ** 2)
    finite_next = ((2 * (q + eps * now) - q +
                    h * h * full_force(q + eps * now)) -
                   (2 * (q - eps * now) - q +
                    h * h * full_force(q - eps * now))) / (2 * eps * phase)
    update_error = np.linalg.norm(finite_next - predicted) / np.linalg.norm(predicted)
    print(f"rotating_update_linearization_error={update_error:.3e}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--side", type=int, default=8)
    run(parser.parse_args().side)
