# Energia periódica e cauda do resíduo de Möbius corrigido no kernel (22/12)

Coeficientes `c_k = μ(k) − N·A_N·𝟙_{k=N}`, resíduo `B_N` de `ATK.ResiduoMoebius`. As fórmulas que
`numerics/lambda_N_moebius_corrigido_cert.py` usava como verificadas numericamente (Franel, `J₂`, constante
de discrepância) agora são teoremas do kernel. Módulo `ATK.EnergiaFranel` (só Mathlib) e ponte
`ATK.EnergiaFranelPonte`; todas as declarações dependem só de `propext`, `Classical.choice`, `Quot.sound`.

## Teoremas

| Teorema | Enunciado |
|---|---|
| `franel` | `Σ_{r<ab} s_a(r)s_b(r) = ab(mdc(a,b)² − 1)/12`, `s_k(r) = (r mod k) − (k−1)/2` |
| `soma_J2`, `J2_ge` | `Σ_{d∣n} J₂(d) = n²`; `4·J₂(n) ≥ n²` (sem `π`) |
| `energia_periodica` | `Σ_{r<L} B(r)² = L·(B̄² + V)` para todo múltiplo comum `L` de `1..N` |
| `variancia_jordan` | `V = (1/12) Σ_{1<d≤N} J₂(d) (Σ_{k≤N, d∣k} c_k/k)²` |
| `variancia_moebius_ge` | `V_N ≥ (1/48)·#{d : N/2 < d < N, d livre de quadrados}` |
| `discrepancia` | `|Σ_{X≤m<X+H} (B(m)² − 𝒬)| ≤ C_N`, `C_N = |B̄|Σ k|c_k| + (1/3)Σ_{a,b}|c_a||c_b| mmc(a,b)` |
| `cauda_exata` | `|Σ_{X≤m<X+H} B(m)²/(m(m+1)) − 𝒬(1/X − 1/(X+H))| ≤ C_N/(X(X+1))`, para todo `H` |
| `truncamento` | `Σ_{X≤m<X+H} B(m)²/(m(m+1)) ≤ K²/X`, `K = 1 + Σ|c_k|` |
| `EnergiaFranelPonte.*` | as mesmas afirmações para `ATK.ResiduoMoebius.B` |

Build: `lake build ATK.EnergiaFranel`, Lean 4.35.0, Mathlib `56a0058`, 1253 jobs. A ponte foi compilada
contra uma cópia literal das definições `A`, `B`, `L` de `ATK.ResiduoMoebius`; a compilação contra o
módulo real entra no próximo `lake build ATKExtra`.

## Intervalos certificados (`numerics/lambda_N_moebius_corrigido_cert_exato.json`)

Soma finita em inteiros com arredondamento dirigido; `𝒬_N` e `C_N` exatos; cauda por `cauda_exata`.

| N | X | W_N | Λ_N = W_N ln N |
|---|---|---|---|
| 10 | 10⁵ | [0,03603538; 0,03603542] | [0,0829745; 0,0829747] |
| 30 | 10⁶ | [0,03671230; 0,03671235] | [0,1248658; 0,1248660] |
| 100 | 10⁷ | [0,03814701; 0,03814708] | [0,1756735; 0,1756738] |
| 300 | 3·10⁷ | [0,0384603; 0,0384609] | [0,2193696; 0,2193724] |
| 1000 | 2·10⁸ | [0,0325897; 0,0325906] | [0,2251218; 0,2251275] |
| 3000 | 2·10⁹ | [0,0360833; 0,0360840] | [0,2888969; 0,2889016] |

## Leitura

`W_N` não decai nesta faixa e `Λ_N` cresce. Para estes coeficientes, `limsup Λ_N < ∞` (o alvo O8 da
rota) não é viável, em acordo com a refutação analítica de `ROTA_NAO_SUAVIZADA.md` e com o teorema de
Báez-Duarte (a série de Möbius não corrigida diverge em `L²(0,∞)`). A rota que segue aberta é a dos
coeficientes suavizados ou ótimos. Nada aqui prova `D_N → 0` nem RH; `FINAL_ROOT` continua `NOT_VERIFIED`.
