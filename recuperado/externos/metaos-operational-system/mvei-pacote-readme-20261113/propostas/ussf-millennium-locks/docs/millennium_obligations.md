# Millennium problem obligations

This document states the hard core of each Millennium Prize Problem and records
what can and cannot be formalized from the USSF program.

## Yang-Mills existence and mass gap

Original hard core:

1. Construct a nontrivial quantum Yang-Mills theory on four-dimensional
   Euclidean space for any compact simple gauge group.
2. Prove that it satisfies the Wightman/Osterwalder-Schrader axioms.
3. Prove a strictly positive mass gap.

USSF status:

The USSF can define an extended classical or effective field theory
`Yang-Mills + phi`.  A positive scalar effective mass in the extended model is
not a proof of the pure Yang-Mills mass gap.

Formal obligation:

```text
YM_USSF_gap(beta, Lambda, rho) > 0
```

may be posed as an extended-system theorem only after the quantization,
Hilbert-space construction, and spectral assumptions are stated.

## Navier-Stokes existence and smoothness

Original hard core:

1. For smooth divergence-free initial data on R^3, prove global smooth
   solutions to incompressible Navier-Stokes, or give a smooth finite-time
   blow-up counterexample.
2. Preserve incompressibility and finite kinetic energy.

USSF status:

The USSF can define a modified forced fluid system with an extra scalar force.
Regularity of the modified system would not prove regularity of the original
unforced incompressible Navier-Stokes equations.

Formal obligation:

```text
E_total(t) <= C(E_total(0), beta, Lambda, nu)
```

must be proven for the coupled system before any regularization claim is
accepted.

## Riemann hypothesis

Original hard core:

All nontrivial zeros of the analytically continued Riemann zeta function have
real part `1/2`.

USSF status:

No valid mathematical reduction from USSF dynamics to zeta zeros is specified.

## P versus NP

Original hard core:

Prove `P = NP` or `P != NP` under standard Turing-machine complexity classes.

USSF status:

No valid mathematical reduction from USSF physics to complexity-class equality
or separation is specified.

## Hodge conjecture

Original hard core:

For smooth complex projective varieties, prove that rational Hodge classes are
rational linear combinations of algebraic cycle classes.

USSF status:

No valid mathematical reduction from USSF scalar-tensor dynamics to rational
Hodge classes is specified.

## Birch and Swinnerton-Dyer conjecture

Original hard core:

For an elliptic curve over the rationals, relate the rank of rational points to
the order of vanishing of its L-function at `s = 1`.

USSF status:

No valid mathematical reduction from USSF dynamics to elliptic-curve L-functions
is specified.

## Poincare conjecture

Historical note:

The Poincare conjecture has already been solved by Perelman and is not an open
Millennium Prize Problem in the same active sense.
