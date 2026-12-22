# Problem Registry

## Millennium Prize Problems (Clay Institute)

| ID | Problem | Status | Year Posed | Prize |
|----|---------|--------|------------|-------|
| P1 | Riemann Hypothesis | OPEN | 1859 | $1M |
| P2 | P vs NP | OPEN | 1971 | $1M |
| P3 | Navier-Stokes | OPEN | ~1845 | $1M |
| P4 | Birch and Swinnerton-Dyer | OPEN | 1965 | $1M |
| P5 | Hodge Conjecture | OPEN | 1950 | $1M |
| P6 | Yang-Mills Mass Gap | OPEN | ~1954 | $1M |
| P7 | Poincaré Conjecture | SOLVED | 1904 | (Perelman, 2003) |

## Extended Problems

| ID | Problem | Status | Category |
|----|---------|--------|----------|
| E1 | Langlands Program | OPEN | Number Theory |
| E2 | Standard Conjectures on Motives | OPEN | Algebraic Geometry |
| E3 | Noncommutative Geometry Classification | OPEN | Operator Algebras |
| E4 | Forcing and Set Theory Questions | VARIOUS | Set Theory |
| E5 | Large Cardinal Hierarchy | OPEN | Set Theory |
| E6 | Complexity Beyond NP | OPEN | Complexity Theory |
| E7 | Higher Category Theory | OPEN | Category Theory |
| E8 | Quantum Foundations | OPEN | Mathematical Physics |

## Problem Properties

### By Type

| Type | Problems |
|------|----------|
| Spectral/Analytic | P1, P4 |
| Complexity | P2 |
| PDE/Analysis | P3, P6 |
| Algebraic Geometry | P4, P5 |
| Topology | P7 |

### By Formalization Status

| Status | Problems |
|--------|----------|
| Fully Formalized | P1 (Δ_RH defined) |
| Partially Formalized | P2, P3, P4, P5, P6 |
| Framework Complete | All |

## Δ-Operator Registry

| Problem | Δ Operator | Domain | Codomain |
|---------|------------|--------|----------|
| P1 | Δ_RH(ρ) = Re(ρ) - 1/2 | Z_nt | ℝ |
| P2 | Δ_NP(L) = C_det - C_ndet | Languages | ℝ≥0 |
| P3 | Δ_NS(u₀) = 1/T_max | H¹ | ℝ≥0 ∪ {∞} |
| P4 | Δ_BSD(E) = ord - rank | E/ℚ | ℤ |
| P5 | Δ_Hodge(α) = d(α, Alg) | H^{p,p} | ℝ≥0 |
| P6 | Δ_YM(A) = m_gap | Connections | ℝ |
| P7 | Δ_Poincaré(M) = χ | 3-manifolds | {0, 1} |

## Cross-References

- [RH Details](clay/RiemannHypothesis/)
- [P vs NP Details](clay/PvsNP/)
- [NS Details](clay/NavierStokes/)
- [BSD Details](clay/BSD/)
- [Hodge Details](clay/Hodge/)
- [YM Details](clay/YangMills/)
- [Poincaré Details](clay/Poincare/)
