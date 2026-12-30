# Background search: occupied phase wall

Pinned C19Core: `49a92eebe11889fa9c152906d7bf5aa3e10b93ff`, via the
shared C19Workspace environment. No action term or parameter was changed.

## The tested family

The previously tested wall joins the occupied states
`(χ, Ψ)=(-(19/2)e₂, -(513/32)e₀)` and
`((19/2)e₂, (513/32)e₀)`. They are not disconnected in the native
**complex** field space. For any real angle `θ`, multiply *both* fields
by `exp(iθ)`. Stage 25 proves the phase has unit norm, so the chi and
matter densities stay fixed, the native on-site co-rotating potential
stays at the same occupied value, and the chi magnitude never vanishes.
At `θ=0` and `θ=π` the path reaches the two required endpoints.

The action's weighted normal-bond restriction gives, for neighboring
phases `z,w`, the exact cost

```
6(19/2)² |w-z|² + (6/361)[(19/2)(513/32)]² |w²-z²|².
```

Stage 25 proves the corresponding complex bond formula, its rotation
invariance, and that the direct sign step costs `2166`, agreeing with
the earlier real axial restriction. Choose `n` equal angle increments
of `π/n`. Lean proves that the sum of the `n` actual bond costs equals
`equalStepPhaseWallEnergy n` and that

```
E_n ≤ [6(19/2)² + (24/361)((19/2)(513/32))²] π²/n.
```

In particular, `equal_step_phase_wall_energy_arbitrarily_small` proves
that for every positive threshold, a sufficiently wide phase rotation
has lower cost. `opposite_sign_step_is_not_full_phase_minimum` rejects
the direct sign step as an energy minimum in this enlarged field class.
`scripts/check_phase_wall_energy.py` reproduces the scale: `E_16≈1272`,
`E_64≈321`, versus `2166` for the single-bond step.

The phase path is an **energy comparison**, not an exact stationary
time-evolving wall at finite `n`. The Lean bond formula is the explicit
normal-direction restriction using the native weights; a general
theorem equating this entire infinite planar reduction with the finite
periodic action is not claimed. The argument rules out a positive
protected *global* wall tension for these opposite occupied endpoints;
it does not rule out every metastable or time-stabilized texture.

## Full-field tangent control

The 12-real-component finite-slab calculation in
`scripts/check_full_wall_tangent.py` independently finds negative
localized curvature for the earlier opposite-phase wall. Its lowest
co-rotating tangent level stays near `-15.52802815` at 48, 64 and
80 layers; a Gaussian trial direction has Rayleigh quotient about
`-8.07`. This is consistent with the phase escape route, but a
negative co-rotating Hessian is not alone a proof of real-time growth.

As a control, the **uniform occupied background** has zero force and
no negative full-tangent levels in the same 48- and 80-layer test
(lowest values are numerical zero, about `1e-10`). It is a viable bulk
background, but it supplies no localized two-dimensional surface. The
two internal four-component Dirac copies remain established only in
the separate free uniform-vacuum derivation; neither has been derived
on a chi texture here.

## Search decision

The occupied sign wall should not be used as a stable surface for
prime-indexed operators. A new surface candidate must pass a full
complex-field tangent test and have an action-derived wall-to-Dirac
map for **both** four-component copies. A periodic winding state,
topological defect of a different codimension, or a dynamically
stabilized texture are possible research directions, not established
solutions. The present project has no stable localized surface
background or native Hecke action.
