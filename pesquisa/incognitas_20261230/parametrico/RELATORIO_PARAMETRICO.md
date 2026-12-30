# Todos os números viram parâmetros (30/12/2026)

> **Nota de atualização (30/12/2026, auditoria de fidelidade).** Este relatório foi escrito tratando os
> sete problemas como abertos. Isso está desatualizado em dois pontos:
> - **RH**: há prova formal externa aceita pelo kernel do Lean (Alpöge/Claude, 20/11/2026; repositório
>   `lsernau/grh-lean`; Lean FRO e Mathlib Initiative declararam "full confidence"; o Clay ainda não
>   decidiu prêmio). O M-Core já a herda em `ATK.Terminal.RH` (`terminal : RiemannHypothesis`), com
>   estatuto de herança externa. Os cálculos daqui (zeros, Li, D_N) seguem válidos como instâncias.
> - **Navier–Stokes**: a OpenAI publicou prova em Lean das alternativas (C) e (D) do Clay (explosão com
>   força); o M-Core a herda em `ATK.NSFechamentoC.navierStokes`. A alternativa (A), regularidade global
>   sem força, que é a folha `nsO3`/`NSReal` do FINAL_ROOT, continua aberta.
> Ver `registro/AUDITORIA_FIDELIDADE_20261230.md`.


Regra: nenhum número fica. O 1/2 vira a/b, os expoentes viram letras, e π, 11/3, o "3" de 3-SAT e o "3" de Beal também viram letras. Só a estrutura fica conhecida: quem multiplica, divide, é potência ou argumento de quem. Depois se impõe a propriedade que define cada objeto (equação funcional, invariância, modularidade) e se deriva até achar os parâmetros. Scripts: `rh_parametrico.py` e `outros_parametricos.py`.

## Riemann

- **Estrutura:** Λ(s) = A^(−s) · Γ(B·s + C) · ζ(s) e Λ(s) = E · Λ(D − s). As incógnitas A, B, C, D, E ocupam o lugar de √π, 1/2, 0, 1 e 1.
- **Busca:**
  - Grade de 41 769 pontos em (B, C, D); para cada ponto, A e E saem por mínimos quadrados lineares.
  - Depois, Levenberg–Marquardt com jacobiano por derivadas numéricas.
  - Na solução encontrada, todos os pontos têm 0 < Re < 1, e ali o mpmath calcula ζ pelo algoritmo de Borwein, sem usar a equação funcional.
- **Resultado:** uma única solução: **A = 1.772453851 (= √π), B = 0.5, C = 0, D = 1, E = 1**.
- **Linha dos zeros, θ = a/b:** a simetria ρ ↔ D − ρ̄ obriga a/b = D/2 = **1/2**. A estrutura fixa a razão, não a e b separados (1/2 = 2/4 = …).
- **Coeficientes a_n:** pelo teorema de Hamburger (1921), uma série de Dirichlet com a equação funcional de ζ é c·ζ. Com essa estrutura, os a_n também voltam a ser 1.
- **Contraexemplo de Davenport–Heilbronn:**
  - É uma combinação de L(s, χ) com χ mod 5. A busca recupera a mesma estrutura: A = 0.79266546 (= √(π/5)), B = 1/2, C = 1/2, D = 1, E = 1. Centro a/b = 1/2.
  - Mesmo assim tem zero **fora da reta**, em **0.808517182457 + 85.6993484854 i** (|f| < 10⁻¹⁵), e o simétrico em 0.191482817543 + 85.6993484854 i.
  - A diferença está na multiplicatividade: a₂·a₃ = −0.0807, enquanto a₆ = 1. Não há produto de Euler.
- **Leitura:** parametrizar devolve todos os números, inclusive o 1/2, mas não decide RH. A equação funcional sozinha permite zeros fora da reta. O que falta provar está no produto de Euler.

## BSD

- **Estrutura:** Θ(K/t) = E · t^W · Θ(t), com Θ(t) = Σ a_n e^(−2πnt) (a_n obtidos por contagem de pontos). As incógnitas K, W, E ocupam o lugar de 1/N, 2 e w·N.
- **Resultado:**

| curva | K | W | w = E·K | centro s = W/2 |
|---|---|---|---|---|
| 11a1 | 1/11.000000000000 | 2.000000000000 | +1.000000000000 | 1 |
| 37a1 | 1/37.000000000000 | 2.000000000000 | −1.000000000000 | 1 |

- **Leitura:** o "s = 1" de BSD é o centro W/2 forçado pela estrutura. A incógnita aberta é a ordem do zero nesse centro.

## Navier–Stokes

- **Estrutura:** ∂ₜu + α(u·∇)u = −ν(−Δ)^γ u − β∇p, com ∇·u = 0, em dimensão d. Os parâmetros são α, β, ν, γ (antes 1) e d (antes 3).
- **α, β, ν não carregam informação.** As escalas U = ν·L^(1−2γ)/α, T = L^(2γ)/ν e P = ν²·L^(2−4γ)/(αβ) levam os três a 1, para qualquer valor positivo.
- **Escala:**
  - a = 2γ − 1, c = 2γ, pressão 4γ − 2.
  - Energia ‖u_λ‖₂² ~ λ^(4γ − 2 − d).
  - s_c = d/2 − 2γ + 1.
- **Limiares:**
  - γ_c(d) = (d + 2)/4, o que dá **γ_c = 5/4 para d = 3**.
  - **d_c = 2 para γ = 1**.
- **Onde está cada caso:**
  - γ ≥ 5/4: regularidade global conhecida (Lions).
  - d = 2: resolvido (Ladyzhenskaya).
  - O problema do milênio é d = 3 com γ = 1, a 1/4 do limiar, do lado supercrítico.

## Yang–Mills

- **O 11/3 sai de uma fórmula de spin.** Nielsen–Hughes dá a contribuição de cada campo como (−1)^(2s)·((2s)² − 1/3):
  - s = 1 (glúon): **11/3**;
  - s = 1/2 (Weyl): −2/3.
- **Coeficiente:** b₀ = 11N/3 − 2n_f/3. Há liberdade assintótica se e só se n_f < 11N/2 (em SU(3), n_f ≤ 16).
- **Dimensão:** [g²] = 4 − d.
  - d < 4: super-renormalizável (2D é resolvido exatamente).
  - **d = 4: marginal. É aí que fica o problema.**
  - d > 4: não renormalizável.
- **O número que sobra:** em Δ = κ·Λ, com Λ = μ·exp(−8π²/(b₀g²)), sobra só κ. Todas as derivadas em g = 0 se anulam, então κ não aparece por derivação.

## P vs NP

- **Parâmetros:** k de k-SAT (antes 3) e densidade α (antes 4.26).
- **Ponto de transição** (máximo de −dP/dα, com n = 60): α_c = 1.4 para k = 2 e 4.2 para k = 3. A literatura dá 1 e ≈ 4.267 no limite n → ∞; com n = 60 há desvio de tamanho finito.
- **Crescimento do DPLL até n = 120:**
  - k = 2: ajusta melhor como **polinômio**, grau 1.04 (R² 0.989, contra 0.880 no modelo exponencial).
  - k = 3: ajusta melhor como **exponencial**, c = 0.064 (R² 0.996, contra 0.921 no modelo polinomial).
- **Leitura:** o "3" é o primeiro k NP-completo (2-SAT ∈ P). Perguntar se P = NP é perguntar se existe algoritmo polinomial em k = 3 para todo algoritmo possível. Isso não é um número a ajustar.

## Hodge

- **Números de Hodge como polinômios no grau d** (interpolação exata):
  - superfície em P³: h^{2,0} = (d−1)(d−2)(d−3)/6 e h^{1,1} = d(2d² − 6d + 7)/3;
  - 3-fold em P⁴: h^{3,0} = (d−1)(d−2)(d−3)(d−4)/24 e h^{2,1} = (d−1)(d−2)(11d² − 17d + 12)/24.
- **Diagonal p = q:** é o centro da simetria h^{p,q} = h^{q,p} no grau 2p.
- **Coeficientes:** com ℤ a afirmação é falsa (Atiyah–Hirzebruch); com ℚ é a conjectura.
- **Pares (n, p) em aberto até n = 6:** (4,2), (5,2), (5,3), (6,2), (6,3), (6,4). O primeiro é n = 4, p = 2.

## Beal

- **Parâmetros:** m, o limiar dos expoentes (antes 3), e χ = 1/x + 1/y + 1/z − 1.
- **Busca:** soluções coprimas com χ < 0 e todos os termos ≤ 10⁷.
  - m = 2: 4 soluções: 2⁵ + 7² = 3⁴ (χ = −1/20), 2⁷ + 17³ = 71² (−1/42), 13² + 7³ = 2⁹ (−1/18), 3⁵ + 11⁴ = 122² (−1/20).
  - **m = 3: 0 soluções.**
- **Leitura:** o "3" é o primeiro limiar sem solução conhecida.

## Síntese

| problema | o que a estrutura força | o que é livre | onde fica o problema |
|---|---|---|---|
| RH | A = √π, B = 1/2, C = 0, D = 1; a/b = 1/2; a_n = 1 | — | zeros exatamente no centro a/b (precisa do produto de Euler) |
| BSD | K = 1/N, W = 2, w = ±1; centro s = 1 | — | ordem do zero no centro |
| NS | expoentes de escala | α, β, ν | γ = 1 < γ_c = 5/4, d = 3 > d_c = 2 |
| YM | 11/3 (s = 1), b₀(N, n_f) | — | d = 4 marginal; κ do gap |
| PNP | — | α | k = 3, primeiro NP-completo |
| Hodge | p = q (centro), h^{p,q}(d) | — | n ≥ 4, 2 ≤ p ≤ n−2, coeficientes ℚ |
| Beal | — | — | m = 3, primeiro limiar sem solução conhecida |

Conclusão: trocar todos os números por parâmetros e impor a estrutura devolve os números (√π, 1/2, 1/N, 2, 11/3). Em todos os sete, o problema aberto fica exatamente num ponto crítico da família: o centro de uma simetria (RH, BSD, Hodge) ou o limiar de um parâmetro (NS, YM, PNP, Beal). O mesmo aparece no modelo p, q, c do atlas, em que RH cai em (p, q) = (1, 1), na fronteira da classificação. A incógnita que resta não é um número; é o que acontece exatamente nesse ponto.
