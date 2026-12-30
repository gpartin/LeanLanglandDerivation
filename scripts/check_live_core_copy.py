"""Finite-time control: release a second matter input on a live chi core.

Uses the action-derived profile solver and full C19 force copied into
live_core_native.py. This tests a matter polarization, not an embedding
of the cubical Dirac fiber into the occupied background.
"""

import argparse
import numpy as np
from live_core_native import full_force, profiles, turn


def run(side: int, steps: int, amplitude: float, mode: str):
    index, r, c, p, kp, kc, residual = profiles(side, 1.25, 1.0)
    h = 1 / (8 * np.sqrt(max(kp, kc)))
    q = np.zeros((2, *index.shape, 3), complex)
    q[0, ..., 0], q[0, ..., 2] = c[index], r[index]
    q[1, ..., 1] = p[index]
    phase = np.ones((2, 1, 1, 1, 3), complex)
    phase[0, 0, 0, 0, 0] = turn(kc, h)
    phase[1, 0, 0, 0, 1] = turn(kp, h).conjugate()

    radial = np.sqrt(c[index] ** 2 + r[index] ** 2)

    def initial(probe):
        current = q.copy()
        if probe and mode == "copied":
            current[1, ..., 0] = amplitude * p[index]
        old = current / phase
        if probe and mode == "copied":
            old[1, ..., 0] = current[1, ..., 0] / phase[1, 0, 0, 0, 1]
        if probe and mode == "parallel":
            # At both input layers the added matter is parallel to the
            # corresponding chi direction, so its wedge variation vanishes.
            current[1, ..., 0] = amplitude * p[index] * c[index] / radial
            current[1, ..., 2] = amplitude * p[index] * r[index] / radial
            old[1, ..., 0] = (amplitude * p[index] * c[index] / radial /
                              (phase[1, 0, 0, 0, 1] * phase[0, 0, 0, 0, 0]))
            old[1, ..., 2] = amplitude * p[index] * r[index] / radial / phase[1, 0, 0, 0, 1]
        return old, current

    base_old, base = initial(False)
    test_old, test = initial(True)
    center = (0,) * 3
    initial_delta = test - base
    force_delta = full_force(test) - full_force(base)
    copied_row_defect = np.linalg.norm(force_delta[1] + kp * initial_delta[1]) / np.linalg.norm(initial_delta[1])
    forbidden_axial_force = np.linalg.norm(force_delta[1, ..., 2]) / np.linalg.norm(initial_delta[1])
    chi_force = np.linalg.norm(force_delta[0]) / np.linalg.norm(initial_delta[1])
    initial_wedge = np.linalg.norm(np.cross(test[0], test[1]) - np.cross(base[0], base[1]))
    print(f"side={side} steps={steps} h={h:.9g} probe={amplitude:g} mode={mode} profile_residual={residual:.3e}")
    print(f"initial_core_share={abs(p[0])**2 / np.sum(p[index]**2):.9g}")
    print(f"wedge_change_per_probe={initial_wedge/np.linalg.norm(initial_delta[1]):.9g} force_defect_per_probe={copied_row_defect:.9g} axial_force_per_probe={forbidden_axial_force:.9g} chi_force_per_probe={chi_force:.9g}")
    probe_norm = np.linalg.norm(initial_delta[1])
    base_turn = 0.0
    probe_turn = 0.0

    for tick in range(1, steps + 1):
        base_old, base = base, 2 * base - base_old + h * h * full_force(base)
        test_old, test = test, 2 * test - test_old + h * h * full_force(test)
        base_turn += np.angle(base[1][center][1] * base_old[1][center][1].conjugate())
        component = 0 if mode == "copied" else 2
        delta_now = test[1][center][component] - base[1][center][component]
        delta_old = test_old[1][center][component] - base_old[1][center][component]
        probe_turn += np.angle(delta_now * delta_old.conjugate())
        if tick in {1, 10, 50, 100, 200, steps}:
            diff = test - base
            matter_norm = np.sum(abs(diff[1]) ** 2)
            center_share = np.sum(abs(diff[1][center]) ** 2) / matter_norm
            axial_share = np.sum(abs(diff[1, ..., 2]) ** 2) / matter_norm
            chi_ratio = np.linalg.norm(diff[0]) / np.linalg.norm(diff[1])
            base_share = np.sum(abs(base[1][center]) ** 2) / np.sum(abs(base[1]) ** 2)
            amplification = np.linalg.norm(diff[1]) / probe_norm
            wedge_change = np.linalg.norm(np.cross(test[0], test[1]) -
                                          np.cross(base[0], base[1])) / probe_norm
            print(f"tick={tick} base_core_share={base_share:.9g} probe_core_share={center_share:.9g} axial_share={axial_share:.9g} chi_to_matter={chi_ratio:.9g} wedge_change_per_launch={wedge_change:.9g} probe_amplification={amplification:.9g} carrier_turn_ratio={probe_turn/base_turn:.9g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--side", type=int, default=8)
    parser.add_argument("--steps", type=int, default=200)
    parser.add_argument("--amplitude", type=float, default=1e-6)
    parser.add_argument("--mode", choices=["copied", "parallel"], default="copied")
    args = parser.parse_args()
    run(args.side, args.steps, args.amplitude, args.mode)
