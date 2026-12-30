"""Numerical same-phase lead for the exact Stage13 rotating-layer equations.

Run: python scripts/search_rotating_interface.py
Requires NumPy and SciPy. This finds finite-slab approximations only. It
does not prove an infinite solution, stability, or a surface Dirac mode.
Stage15 gives a negative phase-curvature criterion met by this candidate;
see check_interface_tangent.py for the opposite-phase alternative.
"""

import numpy as np
from scipy.optimize import root


R = 19 / 2
U = 513 / 32
OMEGA2 = 355585 / 1024
AREA = 12 / 361


def residual(values, layers):
    """The two native recurrences, with odd/even bond symmetry at z=1/2."""
    radius = np.r_[-values[0], values[:layers], R]
    matter = np.r_[values[layers], values[layers:], U]
    product = radius * matter
    dr = 2 * radius[1:-1] - radius[:-2] - radius[2:]
    dp = 2 * product[1:-1] - product[:-2] - product[2:]
    chi_force = (
        (matter[1:-1] ** 2 + 3 * (radius[1:-1] ** 2 - 361) ** 5 / 19**8)
        * radius[1:-1]
        + AREA * matter[1:-1] * dp
        + 12 * dr
    )
    psi_force = (
        (radius[1:-1] ** 2 + matter[1:-1] ** 2 - OMEGA2)
        * matter[1:-1]
        + AREA * radius[1:-1] * dp
    )
    return np.r_[chi_force, psi_force]


def main():
    for layers in (24, 48):
        z = np.arange(1, layers + 1) - 0.5
        seed = np.r_[R * np.tanh(z / 0.4), U + 2 * np.exp(-z / 0.4)]
        result = root(residual, seed, args=(layers,), tol=1e-10)
        error = np.max(np.abs(residual(result.x, layers)))
        print(
            f"layers={layers} converged={result.success} "
            f"max_residual={error:.3g} "
            f"chi_first={result.x[0]:.8f} "
            f"psi_first={result.x[layers]:.8f} "
            f"min_abs_chi={np.min(np.abs(result.x[:layers])):.8f}"
        )
        if not result.success or error > 1e-7:
            raise SystemExit("Finite-slab solve did not meet the numerical tolerance")


if __name__ == "__main__":
    main()
