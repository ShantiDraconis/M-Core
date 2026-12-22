# NOTES/conjecture_registry.md

# Conjecture Registry

This file is the official registry of all conjectures in the project.
Every conjecture must be registered here with a unique ID before being
cited in a paper. Proved conjectures become theorems and are moved to
the relevant paper.

---

## Format

```
### C-NNN: Short name
**Status**: Open / Proved / Disproved / Withdrawn
**Source**: paper or file:section
**Formal statement**: ...
**Maturity level**: 0–7
**Depends on**: list of axioms / lemmas / other conjectures
**Would imply**: consequences
```

---

## Active Conjectures

### C-001: P vs NP Irreversibility

**Status**: Open
**Source**: `PAPERS/01_p_vs_np/paper3_pvsnp.tex`, Conjecture 1
**Formal statement**: Under the axioms of U_I, any I-machine function
F: U_I → U_I with F(I) ∈ Im(ι) must incur super-polynomial computational
overhead.
**Maturity level**: 2 (axioms stated; no lemmas proved)
**Depends on**: Conservativity theorem (Paper 1), I-machine model,
complexity lower-bound technique.
**Would imply**: P ≠ NP (under additional assumptions to be specified).

---

### C-002: RH Rigidity via Zeta Collapse

**Status**: Open
**Source**: `PAPERS/02_riemann/paper4_riemann.tex`, Conjecture 1
**Formal statement**: If ρ is a non-trivial zero of ζ with Re(ρ) ≠ 1/2,
then (Z(ρ), Z(σ(ρ))) is inconsistent with a conserved functional F on the
critical strip.
**Maturity level**: 2 (collapse operator defined; functional F not yet constructed)
**Depends on**: Analytic continuation of ζ in U_I (OL-010).
**Would imply**: Riemann Hypothesis.

---

### C-003: NS No-Collapse for Smooth Data

**Status**: Open
**Source**: `PAPERS/03_navier_stokes/paper5_ns.tex`, Conjecture 1
**Formal statement**: For all smooth, divergence-free initial data u₀,
the symbolic energy E_I(u, t) ≠ I for all t ≥ 0 (global regularity in U_I).
**Maturity level**: 2 (symbolic energy defined; R_I operator not yet rigorous)
**Depends on**: Rigorous definition of R_I (OL-011), integration theory for U_I.
**Would imply**: Global regularity for 3D NS (one direction of the Millennium Problem).

---

### C-004: BSD via L-function Collapse Order

**Status**: Open
**Source**: `PAPERS/04_bsd/paper6_bsd.tex`, Conjecture 1
**Formal statement**: The order of the zero of Λ_I(E, ·) at s = 1 equals
rank(E/ℚ).
**Maturity level**: 1 (collapse operator sketched; no lemmas)
**Depends on**: Arithmetic geometry, Mordell–Weil theory.
**Would imply**: BSD conjecture.

---

## Proved Conjectures (Promoted to Theorems)

*(none yet)*

---

## Withdrawn / Disproved Conjectures

*(none yet)*

---

## Priority Order

For maximum impact, resolve conjectures in this order:
1. C-001 (P vs NP) — most computable, most tractable for the framework
2. C-002 (RH) — functional equation gives strong symmetry constraint
3. C-003 (NS) — energy methods are the best-developed classical tool
4. C-004 (BSD) — requires deeper arithmetic machinery
