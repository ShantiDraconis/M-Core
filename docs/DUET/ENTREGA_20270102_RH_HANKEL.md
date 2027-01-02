# Entrega 02/01/2027 — Gabcke tijolo 3b: círculo de Hankel e representação de Hankel

[1] Enunciados (`f(z) = 1/(eᶻ−1)`, `K s δ = i∫₀^{2π} exp(s(log δ + iφ))·f(δe^{iφ}) dφ`,
`J s δ = ∫₀^δ x^{s−1} f(x) dx`):
- `circulo_eq_salto`: `Re s > 1`, `0 < δ < 2π` ⇒ `K s δ = (e^{2πis} − 1)·J s δ`.
- `hankel_repr`: `Re s > 1`, `0 < δ < 2π` ⇒ `K s δ + (e^{2πis} − 1)∫_δ^∞ x^{s−1}/(eˣ−1) dx = (e^{2πis} − 1)Γ(s)ζ(s)`.
Prova sem teorema de Cauchy: derivada de `K` em `δ` sob a integral (dominação em compacto), relação
`∂_φ u = iδ·∂_δ u` do ramo levantado, teorema fundamental em `φ`, derivada de `J`, constância em `(0, 2π)`
e limites `K, J → 0` quando `δ → 0⁺` (cota `|f(z)| ≤ 2/|z|` para `|z| ≤ 1/2`, `|f(x)| ≤ 1/x` para `x > 0`).

[2] Arquivo: `atk-kernel/ATK/RHHankel20270102.lean`,
SHA-256 `d731164028511f12d1d56b2bc2c904e6972ea0d676e6c385dc8546304ac626bc`, 29 teoremas. Importa
`ATK.RHIntegralBose20270102` (#538).

[3] Axiomas: `circulo_eq_salto`, `hankel_repr` → [propext, Classical.choice, Quot.sound].

[4] Compilação: pino Lean 4.35 / Mathlib 56a0058, rc 0; leanchecker rc 0; ATKExtra rc 0; ciclos 0 [].

[5] Tabela

| ID | Folha | Estado | Consumidor |
|---|---|---|---|
| RH-Gabcke-3b | rh (cota de Gabcke) | CLOSED_MATH (teorema clássico, prova nova no kernel) | tijolo 3c: lado esquerdo inteiro em s |

[6] Conhecido vs novo: representação de Hankel de ζ (Riemann 1859). Nova é a prova no kernel do pino, sem
integrais de contorno da Mathlib. Não é baixa de folha; `GabckeBound` continua hipótese.

[7] Bloqueio mínimo: provar que `s ↦ K s δ + (e^{2πis}−1)∫_δ^∞` é inteira (derivação sob as duas integrais em s);
depois deformar o contorno através dos polos 2πik (resíduos = termos n^{−s}) e estimar no ponto de sela.

Autoauditoria: (1) não; (2) não; (3) não; (4) não (Mathlib sem Hankel; kernel sem duplicata); (5) sim.

Prompt: 02/01 14:07, retomar o tijolo 3b e seguir sem parar (contrato das 11 testemunhas, 01/01 19:23).
