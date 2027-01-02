# Entrega 02/01/2027 — Gabcke tijolo 3c: representação de Hankel para todo s ≠ 1

[1] Enunciados (`0 < δ < 2π`; `H δ s = K s δ + (e^{2πis} − 1)∫_δ^∞ x^{s−1}/(eˣ−1) dx`):
- `differentiable_K`, `differentiable_cauda`, `differentiable_H`: `H δ` é inteira em s.
- `hankel_todo_s`: `s ≠ 1` ⇒ `H δ s = 2πi·e^{iπs}·ζ(s)·Γ(1−s)⁻¹`.
- `zeta_de_hankel`: `s ≠ 1`, `Γ(1−s) ≠ 0` ⇒ `ζ(s) = Γ(1−s)·e^{−iπs}/(2πi)·H δ s` (forma de Riemann).
Prova: derivação sob a integral em s (dominação no círculo e na cauda, com `|log x| ≤ x + 1/x` e
`x^{σ−1} ≤ x^{σ₀} + x^{σ₀−2}`), reflexão `Γ(s)Γ(1−s) = π/sin(πs)` perto de s = 3/2, e unicidade analítica em
`ℂ ∖ {1}` (conexo).

[2] Arquivo: `atk-kernel/ATK/RHHankelInteira20270102.lean`,
SHA-256 `0af1b02d51d4a4db498dd813cb0d0ac22991916d2864dbde980e942c9d711bbb`, 14 teoremas. Importa `ATK.RHHankel20270102` (#539).

[3] Axiomas: `hankel_todo_s`, `zeta_de_hankel`, `differentiable_H` → [propext, Classical.choice, Quot.sound].

[4] Compilação: pino Lean 4.35 / Mathlib 56a0058, rc 0; leanchecker rc 0; ATKExtra rc 0; ciclos 0 [].

[5] Tabela

| ID | Folha | Estado | Consumidor |
|---|---|---|---|
| RH-Gabcke-3c | rh (cota de Gabcke) | CLOSED_MATH (teorema clássico, prova nova no kernel) | tijolo 4: deformação pelos polos 2πik |

[6] Conhecido vs novo: fórmula de Riemann (1859) `ζ(s) = Γ(1−s)/(2πi)∫_C (−x)^s/(eˣ−1) dx/x`. Nova é a prova no
kernel. Não é baixa de folha; `GabckeBound` continua hipótese.

[7] Bloqueio mínimo: deformar o contorno através dos polos 2πik (resíduos dão Σ n^{−s}), mover para a reta do ponto
de sela e estimar o resto; falta o teorema dos resíduos para contornos não compactos (a Mathlib tem Cauchy em
retângulos e círculos).

Autoauditoria: (1) não; (2) não (ζ da Mathlib é usado só como lado direito; a continuação vem da unicidade);
(3) não; (4) não; (5) sim.

Prompt: 02/01 14:07, seguir sem parar do tijolo 3b ao ponto de sela (contrato das 11 testemunhas).
