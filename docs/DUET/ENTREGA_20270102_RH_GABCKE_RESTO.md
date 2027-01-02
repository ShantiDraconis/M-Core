# Entrega DUET 02/01/2027 — RH, tijolo 5a: cota de Gabcke reduzida ao resto de Hankel

**[1] Enunciado.**
- `hardyZ_efa`: para `2πN < δ < 2π(N+1)`, `Z(t) = 2·Re(ω(t)·S_N(½+it)) + ω(t)·R_N(δ,t)` exatamente,
  com `R_N(δ,t) = Γ(1−s)e^{−iπs}/(2πi)·H_N δ s`, `s = ½+it`.
- `gabcke_iff_resto`: `GabckeBound ↔ RestoBound`, onde `GabckeBound` é a forma da rodada 551 da outra frente
  (`RHRSBridge551.lean`, sha256 a1593c3b…, definições copiadas sem alteração) e
  `RestoBound : ∀ t ≥ 200, cos(π rsZ t) ≠ 0 → |Re(ω·R_{rsN t}(δr, t)) − rsCorr t| ≤ 0,127 t^{−3/4}`, `δr N = 2π(N+½)`.
- Auxiliares: `chi_eq_χ` (χ da EFA #544 = Γℝ(1−s)/Γℝ(s) de #537), `T_conj_S` (T_N = conj S_N na reta), `rsSum_eq_S`.

**[2] Arquivo.** `atk-kernel/ATK/RHGabckeResto20270102.lean`, sha256 `6456a870d6292e11c404888a7a9e0f3bffa89a4e7477839759e86fb39546396c`, 9 teoremas (contagem lida no arquivo).

**[3] Axiomas.** `[propext, Classical.choice, Quot.sound]` em `gabcke_iff_resto` e `hardyZ_efa`.

**[4] Log.** Pino Lean 4.35 / Mathlib 56a0058: compila OK; leanchecker 0; ATKExtra rc 0; ciclos `0 []`.

**[5] Tabela.**
| Teorema | Estado |
|---|---|
| chi_eq_χ | CLOSED_MATH (kernel) |
| T_conj_S | CLOSED_MATH (kernel) |
| hardyZ_efa | CLOSED_MATH (kernel) |
| rsSum_eq_S | CLOSED_MATH (kernel) |
| gabcke_iff_resto | CLOSED_MATH (kernel), equivalência, não baixa |
| GabckeBound / RestoBound | OPEN_MATH |

**[6] Conhecido vs novo.** A fórmula de Riemann–Siegel com resto integral é clássica (Siegel 1932, Gabcke 1979). Novo aqui: a versão exata no kernel, sem teorema dos resíduos, a partir de #538–#544.

**[7] Bloqueio mínimo.** Falta provar `RestoBound`: estimativa de ponto de sela de `H_N` (contorno por 2πiN, termo C₀, constante 0,127). Nenhuma baixa; 0/11, 0/7.

**Autoauditoria.** (1) Sem axioma fora do padrão. (2) Conclusão não usada como premissa (`GabckeBound` e `RestoBound` são `def Prop`, nenhuma é hipótese). (3) Sem lema sem prova, sem sorry. (4) Sem duplicata (definições rs* copiadas em namespace próprio, marcadas). (5) Compila sem ciclo.
