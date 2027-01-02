# Entrega 02/01/2027 — Gabcke tijolo 4b-ii: contribuição de um par de polos ±iβ

[1] Enunciados (`P_a(z) = 1/(z−a)`, `c(s) = e^{2πis} − 1`,
`R a s δ = K(P_a) s δ − c(s)∫₀^δ x^{s−1}P_a(x) dx`, `a ≠ 0`, `Re a = 0`):
- `RHHankelAnel.deriv_K`: derivada em δ do círculo de Hankel para F holomorfa num anel `r < |z| < ρ`.
- `R_const`: `Re s > 0`, `|a| < δ₁ ≤ δ₂` ⇒ `R a s δ₂ = R a s δ₁`.
- `R_valor`: `0 < Re s < 1`, `δ > |a|` ⇒ `R a s δ = −c(s)∫₀^∞ x^{s−1}/(x−a) dx` (limite δ → ∞).
- `R_rec`: `Re s > 0`, `δ > |a|` ⇒ `R a (s+1) δ = a·R a s δ`.
- `integral_gP_imag`: `∫₀^∞ x^{s−1}/(x−iβ) dx = A_β(s+1) + iβ·A_β(s)`, `A_β(w) = ∫₀^∞ x^{w−1}/(x²+β²) dx`.
- `R_par`: `β > 0`, `δ > β`, `1 < Re s < 2` ⇒ `R(iβ) s δ + R(−iβ) s δ = c(s)·β^{s−1}·Γ((s−1)/2)·Γ(1−(s−1)/2)`.

[2] Arquivos:
- `atk-kernel/ATK/RHHankelAnel20270102.lean`, SHA-256 `37d7b6dd0f926aae6973bbe961f6a28ea47315f6218c289591ccf0f6be903ee5`, 11 teoremas.
- `atk-kernel/ATK/RHPolo20270102.lean`, SHA-256 `6bcca5064eb5683803e94aa3f466ac1280c4ab9c3b5be60114e222b91f35e326`, 18 teoremas.

[3] Axiomas: `R_par`, `R_valor`, `R_rec` → [propext, Classical.choice, Quot.sound].

[4] Compilação: pino Lean 4.35 / Mathlib 56a0058, rc 0; leanchecker rc 0 nos dois; ATKExtra rc 0; ciclos 0 [].

[5] Tabela

| ID | Folha | Estado | Consumidor |
|---|---|---|---|
| RH-Gabcke-4b-ii | rh (cota de Gabcke) | CLOSED_MATH (clássico, prova nova no kernel) | tijolo 4b-iii/iv: polos de e^{−Nz}/(eᶻ−1) |

[6] Conhecido vs novo: resíduo `2πi·a^{s−1}` de `z^{s−1}/(z−a)` no contorno de Hankel (clássico). Nova é a prova no kernel,
sem teorema dos resíduos: constância em δ, limite δ → ∞ com Mellin (#542) e recorrência em s. Não é baixa de folha.

[7] Bloqueio mínimo: tirar os polos `±2πik` de `e^{−Nz}/(eᶻ−1)` (função com singularidades removíveis, via
`f(z − 2πik) = f(z)`) e aplicar o círculo geral (#541) com raio entre `2πM` e `2π(M+1)`; depois o ponto de sela.

Autoauditoria: (1) não; (2) não; (3) não; (4) não; (5) sim.

Prompt: 02/01 14:07, seguir sem parar até o ponto de sela.
