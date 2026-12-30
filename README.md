# LeanLanglandDerivation

Investigation of arithmetic curves obtained from the unchanged C19 two-field
lattice action. The exact weighted 19-point stencil and Fourier symbol come
from C19Core. The algebraic curve is a *prepared spectral level*; this project
does not claim that native evolution selects that level or produces a Langlands
correspondence.

The first Lean stage proves the planar algebraic level equation on the nonzero
complex torus, its quarter-wave specialization, quartic factorization and
binary-quartic invariants, and the quadratic-in-`y` discriminant factor for
the full planar family. See [DERIVATION.md](DERIVATION.md) for equations and
[RED_TEAM.md](RED_TEAM.md) for gaps.

The second stage proves a modulo-eight obstruction to primitive projective
points. Standard local arithmetic then rules out a rational point on the
spectral curve, so it cannot be identified over `ℚ` with its proposed
Jacobian. The Jacobian and modular-form questions remain open.

Run `python -X utf8 scripts/check_counts.py` for exact finite-field and
eta-product checks through prime 199. This is evidence, not a theorem about
all primes. The pinned C19Core stencil and local Lean stage have compiled;
public repository publication is pending. See [AUDIT.md](AUDIT.md) for precise
status.
