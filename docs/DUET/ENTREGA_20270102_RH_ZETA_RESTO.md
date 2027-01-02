# Entrega 02/01/2027 — Gabcke tijolo 4a: soma parcial de ζ com resto de Hankel exato

[1] Enunciados:
- `ATK.RHHankelGeral.circulo_eq_salto`: para `F` holomorfa em `{0 < |z| < ρ}`, com `|F(z)| ≤ C/|z|` para
  `|z| ≤ r₀` e `|F(x)| ≤ C/x` em `(0, ρ)`, `Re s > 1`, `0 < δ < ρ`: círculo de Hankel `= (e^{2πis} − 1)∫₀^δ x^{s−1}F(x) dx`.
  Também `differentiable_K` e `differentiable_cauda` gerais.
- `ATK.RHZetaResto.zeta_soma_mais_resto`: `F_N(z) = e^{−Nz}/(eᶻ−1)`, `0 < δ < 2π`, todo `N`, `s ≠ 1`,
  `Γ(1−s) ≠ 0` ⇒ `ζ(s) = Σ_{n=1}^{N} n^{−s} + Γ(1−s)·e^{−iπs}/(2πi)·H_N δ s`, com
  `H_N δ s = círculo(F_N) + (e^{2πis} − 1)∫_δ^∞ x^{s−1}F_N(x) dx` inteira em s (`differentiable_HN`).

[2] Arquivos:
- `atk-kernel/ATK/RHHankelGeral20270102.lean`, SHA-256 `ba11ee8b3e8879795a3c1e69cdf325e4face99e30a8e645d5ff72a60ee2a9b1e`, 26 teoremas.
- `atk-kernel/ATK/RHZetaResto20270102.lean`, SHA-256 `8e1bb7d94fea2938b806acaadc4529b1cbd0b1296d0c331d2b5339edfbfd3c76`, 20 teoremas.

[3] Axiomas: `zeta_soma_mais_resto`, `circulo_eq_salto` → [propext, Classical.choice, Quot.sound].

[4] Compilação: pino Lean 4.35 / Mathlib 56a0058, rc 0; leanchecker rc 0 nos dois; ATKExtra rc 0; ciclos 0 [].

[5] Tabela

| ID | Folha | Estado | Consumidor |
|---|---|---|---|
| RH-Gabcke-4a | rh (cota de Gabcke) | CLOSED_MATH (teorema clássico, prova nova no kernel) | tijolo 4b: polos 2πik no resto H_N |

[6] Conhecido vs novo: primeira metade da equação funcional aproximada (Riemann; Edwards cap. 7), com resto exato.
Nova é a prova no kernel. Não é baixa de folha; `GabckeBound` continua hipótese.

[7] Bloqueio mínimo: deformar o contorno de `H_N` pelos polos `±2πik`, `k ≤ M` (resíduos dão `χ(s)Σ_{k≤M} k^{s−1}`),
e estimar o resto na reta do ponto de sela. A versão geral do círculo já aceita `ρ > 2π`; falta a função com polos
subtraídos e o limite `δ → ρ`.

Autoauditoria: (1) não; (2) não; (3) não; (4) não (Mathlib não tem Hankel; a geral generaliza #539 sem substituí-lo); (5) sim.

Prompt: 02/01 14:07, seguir sem parar até o ponto de sela (contrato das 11 testemunhas).
