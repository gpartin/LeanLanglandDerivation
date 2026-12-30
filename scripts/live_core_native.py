"""Exact V3.7 force and periodic live-core profile used by the spin probe.

Adapted from the owner's LeanMuonDerivation research/localized_chi_core.py
and research/nonvanishing_spatial_rest.py at local HEAD c6130102, with
the fixed periodic preparation needed for this control. No dynamics are
fitted, damped, or clamped after launch.
"""

from itertools import product

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import root


OFFSETS = [(s, 2 if sum(k * k for k in s) == 1 else 1)
           for s in product((-1, 0, 1), repeat=3)
           if sum(k * k for k in s) in (1, 2)]


def well(y):
    return 3 * (y - 361) ** 5 / 19 ** 8


def turn(stiffness, h):
    return np.exp(2j * np.arcsin(h * np.sqrt(stiffness) / 2))


def full_force(fields):
    chi, psi = fields
    chi_density, psi_density = np.sum(abs(fields) ** 2, axis=-1, keepdims=True)
    area = np.cross(chi, psi)

    def lap(field):
        return 2 * sum(weight * (field - np.roll(field, offset, axis=(0, 1, 2)))
                       for offset, weight in OFFSETS)

    area_force = lap(area) / 361
    return np.array([
        -(psi_density + well(chi_density)) * chi - lap(chi)
        - np.cross(psi.conj(), area_force),
        -(psi_density + chi_density) * psi
        - np.cross(area_force, chi.conj()),
    ])


def orbit_lattice(side):
    coordinates = np.indices((side,) * 3)
    distances = np.minimum(coordinates, side - coordinates)
    sites, representatives, index, counts = np.unique(
        np.sort(distances, axis=0).reshape(3, -1).T,
        axis=0, return_index=True, return_inverse=True, return_counts=True)
    index = index.reshape((side,) * 3)
    lap = 48 * np.eye(len(sites))
    for offset, weight in OFFSETS:
        targets = np.roll(index, offset, axis=(0, 1, 2)).ravel()[representatives]
        lap[np.arange(len(sites)), targets] -= 2 * weight
    return sites, index, counts, lap


def solve_profiles(function, guess, name):
    answer = root(function, guess, options={"xtol": 5e-12})
    error = np.max(abs(function(answer.x)))
    if not np.isfinite(error) or error > 3e-7:
        raise RuntimeError(f"{name}: residual {error:.3e}; {answer.message}")
    return answer.x


def profiles(side, core_relative=1.25, occupation=1.0):
    sites, index, counts, lap = orbit_lattice(side)
    radius = np.linalg.norm(sites, axis=1)
    size = len(sites)
    core = 19 * core_relative

    def chi_only(data):
        r = data[:size]
        c = np.r_[core, data[size:-1]]
        k = data[-1]
        onsite = well(r * r + c * c)
        return np.r_[onsite * r + lap @ r, (onsite - k) * c + lap @ c]

    r0 = 16 - 12 * np.exp(-radius ** 2 / 1.6)
    c0 = -core * 0.02 * np.exp(-2.2 * (radius[1:] - 1))
    k0 = well(r0[0] ** 2 + core ** 2) + 48
    free = solve_profiles(chi_only, np.r_[r0, c0, k0], "chi-only")
    r, c, kc = free[:size], np.r_[core, free[size:-1]], free[-1]
    if np.min(r) <= 0:
        raise RuntimeError("chi-only profile left the positive axial branch")

    nat = np.diag(r * r + c * c) + (
        r[:, None] * lap * r + c[:, None] * lap * c) / 361
    measure = np.sqrt(counts)
    energies, modes = eigh(measure[:, None] * nat / measure)
    carrier = modes[:, -1] / measure
    if carrier[0] < 0:
        carrier = -carrier
    p = np.sqrt(occupation) * carrier

    def equations(data, amount):
        r, c, p = np.split(data[:-2], 3)
        kp, kc = data[-2:]
        y = r * r + c * c
        ax_area, rot_area = lap @ (r * p), lap @ (c * p)
        loads = np.r_[
            (y + p * p - kp) * p + (r * ax_area + c * rot_area) / 361,
            (p * p + well(y)) * r + lap @ r + p * ax_area / 361,
            (p * p + well(y) - kc) * c + lap @ c + p * rot_area / 361,
        ]
        return np.r_[loads, c[0] - core, np.dot(counts, p * p) - amount]

    data = np.r_[r, c, p, energies[-1], kc]
    for amount in np.linspace(occupation / 4, occupation, 4):
        data[2 * size:3 * size] *= np.sqrt(
            amount / np.dot(counts, data[2 * size:3 * size] ** 2))
        data = solve_profiles(lambda values: equations(values, amount), data, "coupled")
    r, c, p = np.split(data[:-2], 3)
    kp, kc = data[-2:]
    residual = np.max(abs(equations(data, occupation)))
    return index, r, c, p, kp, kc, residual
