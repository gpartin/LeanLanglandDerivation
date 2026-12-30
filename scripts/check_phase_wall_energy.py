"""Reproduce the equal-step occupied phase-wall bond energies.

The Lean module Stage25 proves the action-restricted bond identity and
an arbitrarily small upper bound; this script provides numerical scale.
"""

import math

R = 19/2
U = 513/32


def energy(n):
    assert n > 0
    return n*(24*R**2*math.sin(math.pi/(2*n))**2
              +24*R**2*U**2/361*math.sin(math.pi/n)**2)


def upper(n):
    return (6*R**2+24*R**2*U**2/361)*math.pi**2/n


if __name__ == "__main__":
    assert abs(energy(1)-2166) < 1e-10
    for n in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        assert energy(n) <= upper(n)+1e-9
        print(f"bonds={n:3d} energy={energy(n):12.6f} upper={upper(n):12.6f}")
