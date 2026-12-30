# Two four-component copies on a chi-supported surface

## Which spinors are included?

The separately verified Dirac repo at
`76cd3496654f598c2e90181df35bd749c8364624` proves that the eight
cubical components split into **two distinct four-component internal
copies**, called minus and plus. In `LeanDirac/CopyClassification.lean`,
`free_fermion_copy_pair_embed_intertwines` shows that both copies receive
the same free Hamiltonian, and
`free_fermion_every_copy_matrix_commutes_hamiltonian` describes their
free copy mixing. These are internal copies, not two separately proved
wall-bound electrons. The free result assumes the uniform vacuum.

This repository remains pinned to unchanged C19Core
`49a92eebe11889fa9c152906d7bf5aa3e10b93ff` through the shared
environment. Stage 24 represents both four-component amplitudes as a
pair and applies the exact weighted C19 spatial difference to every
component. It proves

```
L_C19(1_{z=0} u) at (0,0,1), for either copy/component = -6u.
```

Thus neither nonzero copy can remain on a single isolated plane under
that native transport. This is a transport control, not a new derivation
of the spinor field equation in an inhomogeneous chi background. The
earlier `k_z=0` modes are uniform through `z`, so they do not repair the
surface localization issue.

## Occupied chi wall: fuller tangent control

The existing finite-slab opposite-phase wall is an exact-equation
numerical candidate. Previous tests only diagonalized axial chi and
matter-amplitude/phase fluctuations. The new reproducible script
`scripts/check_full_wall_tangent.py` evaluates the pinned action's full
gradient in all **three complex components of chi and psi** (12 real
coordinates per layer), including the co-rotating matter term. Its
finite-difference Hessian agrees with the previous restricted blocks
to about `2e-7`, is symmetric to about `9e-8`, and has a wall residual
about `3e-12` for the opposite-phase profile.

The full tangent exposes omitted transverse channels. At 48, 64 and
80 layers, the lowest opposite-phase level remains approximately
`-15.52802815`, with over 99.98% of its squared amplitude in the
central eight layers. Its dominant channel is transverse chi component
zero, in either real or imaginary part. The native linearized block in
that channel is the scalar tridiagonal operator

```
K_jj = u_j² + 3(r_j²-361)⁵/19⁸ + 24,
K_j,j±1 = -12.
```

Stage 24 proves the relevant exact wedge fact: changing only this
transverse chi component has **zero first-order wedge response** around
the occupied axial profile. The script checks its Hessian block against
the displayed formula to better than `6e-10`. A simple Gaussian trial
profile gives Rayleigh quotient about `-8.07` at 80 layers, independently
confirming a negative direction without relying on an eigensolver. The
same-phase wall also has negative directions (Gaussian quotient about
`-14.37` at 80 layers).

These are finite-slab, co-rotating **energy tangent** results. Negative
curvature makes these prepared walls saddles of that effective functional;
it does not by itself prove time-domain instability in a rotating system.
No rigorous infinite-wall solution, full Dirac copy embedding on the wall,
or prime-indexed chi transfer follows. The numerical tangent's real and
imaginary pairs must not be relabeled as the Dirac minus/plus copies.

## Decision

Both four-component copies are included in the exact isolated-plane
transport test. The wall calculation tests the full underlying chi/psi
fields, but **neither copy has yet been derived on that wall**. The
current opposite-phase wall is not a defensible stable-surface basis for
Hecke operators. A stronger route requires an action-supported background
that passes a full tangent/stability test and an explicit derivation of
both four-component surface copies before defining any transfers.
