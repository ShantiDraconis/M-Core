# Navier–Stokes Bridge Obligations

## Definitions

For sufficiently regular divergence-free velocity fields on R3, define

```text
epsilon_NS(u) = ||(u dot grad)u||_2 / (nu ||Delta u||_2)
```

only when `nu > 0` and `||Delta u||_2 > 0`.

## Proved internal identity

Under `u_lambda(x,t)=lambda u(lambda x,lambda^2 t)`, both numerator and denominator scale by `lambda^(3/2)`. The ratio is therefore scale invariant whenever both sides are defined.

## G6: critical-space bridge — OPEN

Required theorem schema:

```text
H_repo(u, p, f, nu, T)
  -> sup_{0<t<T} ||u(t)||_L3 < infinity.
```

The hypothesis must not contain the conclusion or an equivalent regularity assumption.

## G7: threshold coercivity — OPEN

A proposed threshold `c_star` requires a theorem:

```text
sup_{0<t<T} epsilon_NS(u(t)) <= c_star
  -> sup_{0<t<T} ||u(t)||_L3 < infinity.
```

Required work:

1. exact domain and boundary conditions;
2. solution and forcing classes;
3. denominator-degeneracy treatment;
4. pressure compatibility;
5. uniform estimates with explicit constants;
6. non-circular derivation;
7. comparison with known critical criteria.

Scaling invariance alone does not prove this implication.
