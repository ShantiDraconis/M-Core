# Entrega 01/01 — Gabcke, tijolo 1: Z(t) = ω(t)·ζ(½ + it) no kernel

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515). Registro mestre 293 / 2836, terminal 0. 0/11; 0/7.

## [1] Enunciados (`ATK/RHFaseRS20270101.lean`)
- `omega t = Γℝ(½+it)/‖Γℝ(½+it)‖` (faz o papel de e^{iθ(t)} sem escolher ramo de θ); `norm_omega : ‖ω t‖ = 1`.
- `hardyZ_eq_omega_mul_zeta : (Z t : ℂ) = ω t · ζ(½ + it)`; `hardyZ_eq_re : Z t = Re(ω t · ζ(½ + it))`.
- `termo_rs : n^{−(½+it)} = e^{−it log n}/√n` (n ≥ 1).

É a relação que a Mathlib do pino deixa como TODO em HardyZ.lean, na forma sem ramo em que a outra frente enuncia `GabckeBound` (RHRSBridge551: `rsMain = 2·Re(ω · Σ e^{−it log n}/√n) + correção`).

## [2] Hash
`4d533bde082a156f10ec5769e8548938b8c3dcdd1eedf07e7eb3be785a1f5b46`

## [3] Axiomas
[propext, Classical.choice, Quot.sound].

## [4] Compilação
ce.sh OK; leanchecker 0; ATKExtra rc 0; ciclos `0 []`.

## [5] Tabela
| Teorema | Estado | Bloqueio |
|---|---|---|
| hardyZ_eq_omega_mul_zeta | PROVADO | — |
| GabckeBound (outra frente) | HIPÓTESE | ver [7] |

## [6] Conferência do enunciado de `GabckeBound` (fora do kernel)
`docs/DUET/gabcke/confere_enunciado.py` (mpmath, 30 dígitos): em t = 200, 500, 1000, 1413,47, 5000, 20 000, |Z(t) − rsMain(t)| fica abaixo de 0,127·t^(−3/4) em todos (p.ex. t = 200: 4,7·10⁻⁴ ≤ 2,4·10⁻³). O sinal e a fórmula da 1ª correção batem com a forma clássica C₀(p) = cos(2π(p² − p − 1/16))/cos(2πp). Evidência de que a hipótese não é falsa nem vazia; não é prova.

## [7] Próximos tijolos (cada um é teorema a provar, não hipótese)
1. Fórmula de Riemann–Siegel exata: representação integral de Riemann de ζ(s) (integral de contorno com e^{iπx²}) e a equação funcional aproximada com resto exato.
2. Estimativa de ponto de sela da integral de resto com os termos C₀ e o resto de ordem t^(−3/4).
3. Constante explícita 0,127 para t ≥ 200 (Gabcke 1979, tese; números da tese precisam ser refeitos em aritmética verificada).
A Mathlib do pino não tem 1 nem 2. Estimativa: semanas de formalização.

## Autoauditoria
1 Não. 2 Não. 3 Não. 4 Não (nenhum `omega`/`hardyZ_eq_re` no ATK antes; a outra frente usa a forma mas não prova a relação). 5 Não.

## Adendo (M-Core #537): tijolo 2, fator χ e ω²χ = 1
`ATK/RHChiRS20270101.lean` `f675df1f89e863541ec687888689001a6833aa7cfa89af5dc199613eb2bf623d`
- `chi s = Γℝ(1−s)/Γℝ(s)`; `zeta_eq_chi_mul_reta : ζ(½+it) = χ(½+it)·ζ(½−it)` (da equação funcional da Mathlib).
- `omega_sq_mul_chi : ω(t)²·χ(½+it) = 1` (χ = e^{−2iθ} sem ramo); `omega_mul_chi_conj : ω·χ = conj ω`.
- É o passo algébrico que junta as duas somas da equação funcional aproximada em 2·Re(ω Σ n^{−½−it}).
- Axiomas padrão; leanchecker 0; ATKExtra rc 0; ciclos 0.
- Falta (análise, não álgebra): a equação funcional aproximada com resto exato e o ponto de sela do resto. O kernel já tem a primeira aproximação ζ(s) = Σ_{n≤N} n^{−s} + N^{1−s}/(s−1) − s∫_N^∞ {u}u^{−s−1}du (`ZetaTruncada.zeta_truncada`, #285), que dá |ζ| ≪ log t, mas não a soma de tamanho √t de Riemann–Siegel.
