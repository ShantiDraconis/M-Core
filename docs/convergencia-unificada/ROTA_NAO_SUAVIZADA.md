# Rota não suavizada refutada; rota suavizada certificada (22/12)

## 1. `W_N ↛ 0` para μ truncado e corrigido — REFUTED (analítico; passos iniciais no kernel)

Coeficientes `c_k = μ(k) − N·A_N·𝟙_{k=N}` (`ATK.ResiduoMoebius.B`).

**Kernel (`ATK.RotaNaoSuavizada`, 3 axiomas padrão):**
* `B_bloco`: em `N ≤ m < 2N`, `B_N(m) = M(m) − M(N) + N·A_N = M(m) − C_N`.
* `bloco_cota`, `mertens_bloco`: `Σ_{N≤m<2N} (M(m) − C_N)² ≤ 4N²·Σ_{N≤m<2N} B_N(m)²/(m(m+1)) ≤ 4N²·W_N`.

**Analítico (argumento do pacote, conferido):**
1. Se `W_N → 0`: com blocos sobrepostos (`N`, `3N/2`, `2N`), `|C_a − C_b|²·(N/2) ≤ 2(∫|M−C_a|² + ∫|M−C_b|²) = o(N²)`,
   logo `C_{2N} − C_N = o(√N)`; somando a série diádica (dominada pelo último termo), `C_N = o(√N)` e
   `Σ_{N≤m<2N} M(m)² = o(N²)`.
2. `F(s) = ∫_1^∞ M(x) x^{−s−1} dx = 1/(sζ(s))` em `Re s > 1`; por Cauchy–Schwarz em cada bloco diádico,
   `∫_N^{2N} |M| x^{−σ−1} = o(N^{1/2−σ})`, então `F` estende-se analiticamente a `Re s > 1/2` e
   `δ·F(ρ₀ + δ) → 0` para `ρ₀ = 1/2 + iγ`.
3. Num zero `ρ₀` da linha, `1/(sζ(s))` tem polo: se simples, `δ·F(ρ₀+δ) → 1/(ρ₀ ζ'(ρ₀)) ≠ 0`. O primeiro
   zero `ρ₁ ≈ 1/2 + 14,1347i` é simples e está na linha (certificado Arb, item (B) de
   `ZEROS_TRUNCADOS_E_INFINITO.md`). Contradição.

Dependências que não estão no kernel: transformada de Mellin de `M(x)` (`1/(sζ(s))`, Re s > 1),
continuação analítica por convergência dominada, item (B). Numérico concorda: `W_N ∈ [0,032; 0,039]`
para `N = 10 … 3000` (`numerics/lambda_N_moebius_corrigido_cert.json`).

**Cota sob zero à direita da linha (analítica):** `R_N` é suportado em `(0, 1/N]` (`B_nulo_abaixo`);
num zero `ρ = σ + iγ`, `σ > 1/2`, `∫_0^{1/N} R_N(x) x^{ρ−1} dx = 1/ρ` e Cauchy–Schwarz dão
`W_N ≥ (2σ − 1)·N^{2σ−1}/|ρ|²`. Dependência fora do kernel: transformada de Mellin de `ρ_k`
(`−ζ(s)/(s k^s)` em `0 < Re s < 1`).

## 2. Rota suavizada `c_k = μ(k)(1 − ln k/ln N)` — distância certificada

`numerics/nyman_beurling_suave_cert.json`. Aqui `S = Σ c_k/k ≠ 0`, o resíduo não é constante em cada
`[m, m+1)`; a conta é `‖r‖² = S² + Σ_m ∫_m^{m+1} (a_m − S y)²/y² dy`, `a_m = 1 + Σ c_k⌊m/k⌋`. Cauda: média
periódica `ē` (Franel + `J₂`) mais Abel (`ATK.ResiduoMoebius.cauda_abel`), mais o erro de ponto flutuante
(cumsum reiniciada por bloco com `fsum`).

| N | X | ‖r_N‖² | ‖r_N‖²·ln N |
|---|---|---|---|
| 10 | 2·10⁵ | 0,671485 | 1,5462 |
| 30 | 10⁶ | 0,324490 | 1,1037 |
| 100 | 3·10⁶ | 0,178475 ± 1e−6 | 0,8219 |
| 300 | 10⁷ | 0,11687 ± 1,2e−5 | [0,6665; 0,6667] |
| 1000 | 2·10⁷ | 0,08129 ± 1,6e−4 | [0,5605; 0,5626] |
| 3000 | 4·10⁷ | 0,0610 ± 2,0e−3 | [0,4731; 0,5044] |

`‖r_N‖²` é cota superior de `D_N` (com a lacuna `‖r‖² = integral` já registrada). A distância cai em
toda a faixa; `‖r_N‖²·ln N` ainda decresce em `N = 3000`, sem estabilizar. A constante prevista por
Bettin–Conrey–Farmer para esta escolha (sob RH e uma conjectura sobre somas de `1/|ζ'(ρ)|²`) é
`2 + γ − ln 4π ≈ 0,046`; os valores observados estão acima dela, e os termos de ordem `1/ln² N`
explicam a diferença só se a queda continuar. Estado: CONVERGING (observado); não fecha w_RH.
