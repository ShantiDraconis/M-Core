# Entrega 02/01/2027 — Gabcke tijolo 3a: representação integral de Riemann

[1] Enunciado: para `Re s > 1`, `Γ(s)·ζ(s) = ∫₀^∞ x^{s−1}/(eˣ − 1) dx`
(`ATK.RHIntegralBose.gamma_mul_zeta`). Auxiliares: `termo` (∫ x^{s−1}e^{−(n+1)x} = (n+1)^{−s}Γ(s)),
`serie_geom` (Σ_{n≥0} x^{s−1}e^{−(n+1)x} = x^{s−1}/(eˣ−1), x > 0), `norma_termo`, `integravel_termo`,
`integral_norma_termo`. A Mathlib do pino não tem esta identidade.

[2] Arquivo: `atk-kernel/ATK/RHIntegralBose20270102.lean`,
SHA-256 `a38d009f4a1a8a93cd4eda5c98a963305708f76d9e83bb4b87201e8d00db1688`, 6 teoremas.

[3] Axiomas (`#print axioms`): `gamma_mul_zeta` e `serie_geom` → [propext, Classical.choice, Quot.sound].

[4] Compilação: pino Lean 4.35 / Mathlib 56a0058, rc 0; leanchecker rc 0; ATKExtra rc 0; ciclos 0 [].

[5] Tabela

| ID | Folha | Estado | Consumidor |
|---|---|---|---|
| RH-Gabcke-3a | rh (cota de Gabcke) | CLOSED_MATH (teorema clássico, prova nova no kernel) | próximo tijolo: integral de contorno de Riemann |

[6] Conhecido vs novo: a identidade é de Riemann (1859); nova é a prova no kernel do pino. Não é baixa de folha.
`GabckeBound` continua hipótese.

[7] Bloqueio mínimo: para a fórmula de Riemann–Siegel falta a continuação por contorno de Hankel
(ζ(s) = Γ(1−s)/(2πi)·∮ (−x)^{s−1}/(eˣ−1) dx) e a estimativa do ponto de sela; a Mathlib do pino não tem
integrais de contorno de Hankel.

Autoauditoria: (1) axioma fora do padrão: não; (2) conclusão como premissa: não; (3) lema sem prova ou import:
não; (4) duplicata: não (busca na Mathlib e no kernel); (5) compila sem ciclo: sim.

Prompt: retomada do tijolo 3 da cota de Gabcke, 02/01 08:35 (contrato das 11 testemunhas, 01/01 19:23).
