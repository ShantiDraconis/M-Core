# A seta D_N → 0 e o resíduo de Möbius corrigido (22/12)

Gate: todos os teoremas abaixo usam só `propext`, `Classical.choice`, `Quot.sound`.
Nenhuma etapa usa RH ou consequência dela: `SetaDN` e `ResiduoMoebius` importam só
`ContracaoDN`, `NecessidadeRH`, `ZerosTruncados` (RH aparece apenas como conclusão).

## 1. Alvos de potência: refutados (`ATK.SetaDN`, kernel)

| Teorema | Conteúdo | Estado |
|---|---|---|
| `potencia_implica_rh` | `D_N ≤ C·N^{−δ}` ⇒ RH | CLOSED_MATH |
| `potencia_refutada_de_piso` | `PisoLog` (Burnol, `D_N ≥ c/log(N+2)`) ⇒ nenhum `D_N ≤ C·N^{−δ}` | condicional a `PisoLog` (teorema publicado, não formalizado) |
| `potencia_refutada_fora` | `¬RH` ⇒ nenhum `D_N ≤ C·N^{−δ}` | CLOSED_MATH |
| `energia_potencia_refutada` | `D_N ≤ E_N/N`, `E_N ≤ C·N^α`, `α < 1`: impossível sob `PisoLog` | condicional a `PisoLog` |
| `uniforme_refutada` | `|B_N(m)| ≤ C·N^{1/2−ε}` uniforme: impossível sob `PisoLog` | condicional a `PisoLog` |
| `rh_iff_energia_o` | RH ⟺ existe `E` com `D_N ≤ E_N/N` e `E_N = o(N)` | CLOSED_MATH (alvo correto) |
| `tendsto_zero_iff_soma_log` | `d_N → 0` ⟺ `Σ −log(d_{k+1}/d_k) → ∞` (forma produto `D₁∏q_k`) | CLOSED_MATH |

## 2. Etapas aritméticas (kernel)

* `ATK.SetaDN.moebius_floor`: `Σ_{1≤k≤m} μ(k)⌊m/k⌋ = 1`.
* `ATK.SetaDN.hasSum_telescopica`: `Σ_{m≥N} 1/(m(m+1)) = 1/N`.
* `ATK.SetaDN.integral_inv_sq`: `∫_m^{m+1} y^{−2} dy = 1/(m(m+1))`.
* `ATK.ResiduoMoebius`: `B_eq_soma_alta` (forma `Σ_{N<k≤m}`), `B_nulo_abaixo` (`B_N(m) = 0` para
  `1 ≤ m < N`), `B_frac` (`B_N(m) = 1 + Σ μ(k){m/k} − N A_N{m/N}`), `B_periodico_mmc`
  (`B_N(m + L_N) = B_N(m)`), `media_periodica` (`B̄_N = 1 + (M(N) − N A_N)/2`).
* `abel_cota`, `cauda_abel`: janelas de `B² − 𝒬` limitadas por `C` ⇒
  `|Σ_{m≥X}(B(m)² − 𝒬)/(m(m+1))| ≤ C/(X(X+1))` (forma finita, todo `H`).
* `peso_bloco`: no bloco `[2ʲN, 2ʲ⁺¹N)`, `1/(m(m+1))` fica entre `(1/4N)2^{−j}/(2ʲN)` e
  `(1/N)2^{−j}/(2ʲN)` — a cota multiescala `(1/4N)Σ2^{−j}Q_{N,j} ≤ W_N ≤ (1/N)Σ2^{−j}Q_{N,j}`.

## 3. Lacunas exatas (ligadas a w_RH)

* **Integral → série**: `‖R_N‖² = W_N` (com `R_N = χ − Σ c_k ρ_k`, `c_k = −μ(k) + N A_N 𝟙_{k=N}`,
  donde `D_N ≤ W_N`). A conta é a do pacote (suporte em `(0,1]`, `y = 1/t`, constância em `[m,m+1)`),
  mas a troca de variáveis e a soma de integrais em infinitos intervalos não estão no kernel.
  VERIFICATION_REQUIRED.
* **Franel**: `Cov({m/a},{m/b}) = (mdc(a,b)² − 1)/(12ab)` é a identidade de Franel (1924). Verificada
  em aritmética racional exata para todo `a, b ≤ 30`; não está no kernel. A rota fica próxima da
  equivalência Franel–Landau (discrepância de Farey ⟺ RH), que é conhecida; a equivalência com este
  resíduo específico não está demonstrada.
* **`V_N ≥ 3N/(2π⁴) − O(√N)`**: o argumento (só `N/2 < d < N` contribui, `J₂(d)/d² ≥ 6/π²`,
  densidade dos livres de quadrados) está correto e independe de Burnol; depende de Franel e da
  densidade `Σ_{n≤x} μ(n)² = 6x/π² + O(√x)`, que não estão no kernel. Numérico: `V_N/N` entre
  0,0255 e 0,0359 para `N = 10 … 3000` (≥ 0,0154).
* **Transferência periódica → ponderada**: `W_N = P_N(X) + 𝒬_N/X + O(C_N/X²)` é exata, mas
  `C_N ~ N⁴`, então só controla `X ≫ N²`. Com `X = N` não há controle. Elo aberto.

## 4. `Λ_N = ln N · W_N` certificado (`numerics/lambda_N_moebius_corrigido_cert.json`)

`W_N = P_N(X) + 𝒬_N/X ± (C_N/(X(X+1)) + erro de ponto flutuante)`; `P_N(X)` somado exatamente
(inteiros exatos para `Σμ(k)⌊m/k⌋`, `fsum`), `𝒬_N = B̄² + V_N` (Franel + `J₂`).

| N | X | W_N | Λ_N |
|---|---|---|---|
| 10 | 10⁵ | 0,0360354 ± 2e−8 | [0,082975; 0,082975] |
| 30 | 10⁶ | 0,0367123 ± 2e−8 | [0,124866; 0,124866] |
| 100 | 3·10⁶ | 0,0381471 ± 3e−7 | [0,175672; 0,175675] |
| 300 | 10⁷ | 0,0384606 ± 2e−6 | [0,219358; 0,219384] |
| 1000 | 2·10⁷ | 0,032590 ± 7e−5 | [0,224662; 0,225584] |
| 3000 | 4·10⁷ | 0,03608 ± 1,3e−3 | [0,278211; 0,299583] |

`W_N` fica entre 0,032 e 0,039 de `N = 10` a `3000`; `Λ_N` cresce como `ln N`. Para estes
coeficientes (μ truncado com correção em `N`), nada indica `W_N → 0` nessa faixa.

Comparação (`numerics/nyman_beurling_mu_corrigido_suave.json`, sem certificado de cauda): com os
coeficientes suavizados `μ(k)(1 − ln k/ln N)` (sem correção), `‖r‖²` cai de 0,671 (N=10) para
0,081 (N=1000), e `‖r‖²·ln N` de 1,55 para 0,56. A rota viável usa coeficientes suavizados, não o
μ truncado corrigido.

Estados: alvo correto `E_N = o(N)` ⟺ RH (CLOSED_MATH como equivalência); RH OPEN_MATH;
FINAL_ROOT_CLASSICAL 0/7.
