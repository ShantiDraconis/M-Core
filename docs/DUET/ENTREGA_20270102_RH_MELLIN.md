# Entrega 02/01/2027 — Gabcke tijolo 4b-i: transformadas de Mellin de 1/(1+u) e 1/(x²+β²)

[1] Enunciados:
- `mellin_inv_one_add`: `0 < Re s < 1` ⇒ `∫₀^∞ u^{s−1}/(1+u) du = Γ(s)Γ(1−s)` (e `= π/sin(πs)`, `mellin_inv_one_add_sin`).
- `mellin_inv_one_add_sq`: `0 < Re w < 2` ⇒ `∫₀^∞ u^{w−1}/(1+u²) du = ½Γ(w/2)Γ(1−w/2)`.
- `mellin_quad`: `β > 0`, `0 < Re w < 2` ⇒ `∫₀^∞ x^{w−1}/(x²+β²) dx = β^{w−2}·½Γ(w/2)Γ(1−w/2)`.
Prova: Fubini com `1/(1+u) = ∫₀^∞ e^{−(1+u)t} dt` e duas integrais de Γ; depois `u = y^{1/2}` e `x = βu`.
Servem para a contribuição dos polos `±2πik` (o par dá `∫ x^{s}/(x²+β²)`, a diferença `∫ x^{s−1}/(x²+β²)`).

[2] Arquivo: `atk-kernel/ATK/RHMellin20270102.lean`,
SHA-256 `c428e94286fbbfb81c4fdcd9ece366fa551a94a77412491dbe37fa492c429aa2`, 11 teoremas.

[3] Axiomas: `mellin_inv_one_add`, `mellin_quad` → [propext, Classical.choice, Quot.sound].

[4] Compilação: pino Lean 4.35 / Mathlib 56a0058, rc 0; leanchecker rc 0; ATKExtra rc 0; ciclos 0 [].

[5] Tabela

| ID | Folha | Estado | Consumidor |
|---|---|---|---|
| RH-Gabcke-4b-i | rh (cota de Gabcke) | CLOSED_MATH (clássico, prova nova no kernel) | tijolo 4b-ii: resíduos dos polos ±2πik |

[6] Conhecido vs novo: transformadas de Mellin clássicas; a Mathlib do pino não as tem. Nova é a prova no kernel.
Não é baixa de folha; `GabckeBound` continua hipótese.

[7] Bloqueio mínimo: usar estas fórmulas para fechar a contribuição de cada polo (constância em δ > 2πk, limite δ → ∞,
recorrência s ↦ s+1) e tirar os polos de `e^{−Nz}/(eᶻ−1)`.

Autoauditoria: (1) não; (2) não; (3) não; (4) não; (5) sim.

Prompt: 02/01 14:07, seguir sem parar até o ponto de sela.
