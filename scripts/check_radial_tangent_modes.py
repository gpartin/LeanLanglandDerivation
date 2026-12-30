"""Diagonalize the exact tangent on the prepared core's radial orbit sector.

This finite periodic-box calculation checks whether the chi-dressed
transverse launch overlaps a small localized eigenspace. It does not
identify the cubical Dirac fiber or prove infinite-volume stability.
"""

import argparse

import numpy as np
from scipy.linalg import eig

from check_live_core_tangent import frame, linear_force
from live_core_native import orbit_lattice, profiles


def run(side):
    sites, index, counts, _ = orbit_lattice(side)
    _, r, c, p, kp, kc, residual = profiles(side)
    m = len(sites)
    q = np.zeros((2, *index.shape, 3), complex)
    q[0, ..., 0], q[0, ..., 2] = c[index], r[index]
    q[1, ..., 1] = p[index]
    representatives = [np.argwhere(index == i)[0] for i in range(m)]
    coords = tuple(np.array(representatives).T)
    labels = [(field, component, part, orbit)
              for field in range(2) for component in range(3)
              for part in range(2) for orbit in range(m)]
    matrix = np.empty((len(labels), len(labels)))
    empty = np.zeros_like(q)
    radial_leakage = 0.0

    for col, (field, component, part, orbit) in enumerate(labels):
        seed = empty.copy()
        seed[field, ..., component] = (1j if part else 1) * (index == orbit) / np.sqrt(counts[orbit])
        response = linear_force(q, seed)
        for outfield in range(2):
            for outcomp in range(3):
                values = response[outfield, ..., outcomp]
                radial_leakage = max(radial_leakage,
                    np.max(abs(values - values[coords][index])))
        for row, (outfield, outcomp, outpart, outorbit) in enumerate(labels):
            value = response[outfield, *coords, outcomp][outorbit]
            matrix[row, col] = (value.imag if outpart else value.real) * np.sqrt(counts[outorbit])

    asymmetry = np.max(abs(matrix - matrix.T))
    energies, modes = np.linalg.eigh((matrix + matrix.T) / 2)
    print(f"side={side} orbit_count={m} real_dimension={len(labels)} profile_residual={residual:.3e} tangent_asymmetry={asymmetry:.3e} radial_leakage={radial_leakage:.3e}")

    for component in (0, 2):
        launch = np.zeros(len(labels))
        for row, (field, comp, part, orbit) in enumerate(labels):
            if field == 1 and comp == component and part == 0:
                launch[row] = p[orbit] * np.sqrt(counts[orbit])
        launch /= np.linalg.norm(launch)
        overlaps = abs(modes.T @ launch) ** 2
        for idx in np.argsort(overlaps)[-4:][::-1]:
            mode = modes[:, idx]
            chi_share = sum(mode[row] ** 2 for row, label in enumerate(labels)
                            if label[0] == 0)
            core_share = sum(mode[row] ** 2 for row, label in enumerate(labels)
                             if label[3] == 0)
            print(f"launch=psi{component} eigenvalue={energies[idx]:.9g} overlap={overlaps[idx]:.6g} chi_share={chi_share:.6g} core_share={core_share:.6g}")

    # A physical co-rotating sector needs closure under the component
    # phase frame as well as under J. Include both real/imag partners of
    # the two localized force eigenvalues before testing frame closure.
    targets = []
    for component in (0, 2):
        launch = np.zeros(len(labels))
        for row, (field, comp, part, orbit) in enumerate(labels):
            if field == 1 and comp == component and part == 0:
                launch[row] = p[orbit] * np.sqrt(counts[orbit])
        launch /= np.linalg.norm(launch)
        targets.append(energies[np.argmax(abs(modes.T @ launch) ** 2)])
    selected = np.flatnonzero(np.min(abs(energies[:, None] - targets), axis=1) < 1e-7)
    basis = modes[:, selected]
    h = 1 / (8 * np.sqrt(max(kp, kc)))
    phases = frame(kp, kc, h)[:, 0, 0, 0, :]

    def turn_basis(v):
        out = np.zeros_like(v)
        for field in range(2):
            for component in range(3):
                real_rows = [i for i, label in enumerate(labels)
                             if label[0] == field and label[1] == component and label[2] == 0]
                imag_rows = [i for i, label in enumerate(labels)
                             if label[0] == field and label[1] == component and label[2] == 1]
                phase = phases[field, component]
                out[real_rows] = phase.real * v[real_rows] - phase.imag * v[imag_rows]
                out[imag_rows] = phase.imag * v[real_rows] + phase.real * v[imag_rows]
        return out

    rotated = np.column_stack([turn_basis(basis[:, col])
                               for col in range(basis.shape[1])])
    outside = rotated - basis @ (basis.T @ rotated)
    print(f"localized_sector_real_dimension={len(selected)} eigenvalues={targets} frame_outside_max={np.max(np.linalg.norm(outside, axis=0)):.9g}")

    # The chi-1 / matter-0,2 transverse block is the smallest component
    # sector containing the two launches and their chi feedback. Test its
    # closure, then diagonalize the actual two-layer co-rotating update.
    keep = np.array([label[0:2] in ((0, 1), (1, 0), (1, 2)) for label in labels])
    leakage = np.max(abs(matrix[np.ix_(~keep, keep)]))
    transverse = matrix[np.ix_(keep, keep)]
    transverse_labels = [label for label, yes in zip(labels, keep) if yes]
    position = {label: i for i, label in enumerate(transverse_labels)}
    size = len(transverse_labels)
    rotation = np.zeros((size, size))
    for field, component, _, orbit in transverse_labels:
        phase = phases[field, component]
        re = position[field, component, 0, orbit]
        im = position[field, component, 1, orbit]
        rotation[re, re] = rotation[im, im] = phase.real
        rotation[re, im] = -phase.imag
        rotation[im, re] = phase.imag
    inverse = rotation.T
    evolution = np.block([
        [inverse @ (2 * np.eye(size) + h*h*transverse), -inverse @ inverse],
        [np.eye(size), np.zeros((size, size))],
    ])
    eigenvalues, eigenvectors = eig(evolution)
    candidates = []
    for value, vector in zip(eigenvalues, eigenvectors.T):
        if np.angle(value) <= 1e-7:
            continue
        current = vector[:size]
        norm = np.sum(abs(current) ** 2)
        if norm < 1e-12:
            continue
        core_share = sum(abs(current[i]) ** 2 for i, label in enumerate(transverse_labels)
                         if label[3] == 0) / norm
        chi_share = sum(abs(current[i]) ** 2 for i, label in enumerate(transverse_labels)
                        if label[0] == 0) / norm
        candidates.append((core_share, value, chi_share))
    print(f"transverse_real_dimension={size} tangent_block_leakage={leakage:.3e}")
    for core_share, value, chi_share in sorted(candidates, reverse=True,
                                               key=lambda item: item[0])[:8]:
        trace2 = value ** 2 + value ** -2
        trace7 = value ** 7 + value ** -7
        print(f"floquet_abs={abs(value):.9g} floquet_angle={np.angle(value):.9g} core_share={core_share:.6g} chi_share={chi_share:.6g} power_a2={trace2.real:.9g} power_a7={trace7.real:.9g} power_imag_max={max(abs(trace2.imag), abs(trace7.imag)):.2e}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--side", type=int, default=8)
    run(parser.parse_args().side)
