# Lacuna genuína de O1 (Riemann, atlas legado): redução a uma hipótese analítica

O1 (`ATK.Conditional.Riemann.UniformLogBound`): existe K com D_N ≤ K / log(N+2) para todo N. Aqui
D_N = d_N², o quadrado da distância de Nyman–Beurling–Báez-Duarte.

- Bettin–Conrey–Farmer (arXiv:1211.5191), Teorema 1: sob RH e Σ_{|Im ρ|<T} 1/|ζ'(ρ)|² ≪ T^{3/2−δ},
  o polinômio V_N(s) = Σ_{n≤N} (1 − log n/log N) μ(n) n^{−s} dá distância ao quadrado
  ~ (2 + γ − log 4π)/log N. Como d_N² é o ínfimo, isso implica O1.
- RH tem prova formal externa (Alpöge/Claude, 2026; `ATK.HerancaRH`).
- Logo **O1 ⇐ J₋₁(T) := Σ_{|γ|<T} 1/|ζ'(ρ)|² ≪ T^{3/2−δ}**, uma hipótese de momento negativo do
  tipo Gonek–Hejhal (conjecturalmente J₋₁(T) ~ (6/π³)·T). Ela implica zeros simples e está aberta.
- Cota inferior incondicional (Burnol): liminf d_N² log N ≥ Σ m(ρ)²/|ρ|² = 2 + γ − log 4π sob zeros simples.
- Numérico (pesquisa/incognitas_20261230): D_400 · log 400 = 0.046181, para C₀ = 0.046191.

Próximo alvo formal: enunciar em Lean `J₋₁ ≪ T^{3/2−δ} → UniformLogBound` como ponte publicada
(Bettin–Conrey–Farmer), com RH herdada; a lacuna aberta passa a ser só J₋₁.
