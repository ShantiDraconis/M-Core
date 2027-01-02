# Entrega DUET 02/01/2027 — BSD-B6 via E27: lado eta e redução à identidade de coeficientes

Ponte pedida a partir do checkpoint M-private acc6f04f (rodada 566). Não altera o registro mestre.

**[1] Enunciado.**
- `theta_hasSum`: para `x > 0`, `θ(√3,x) = η(i√3x)²η(ix/√3)² = Σ_{k∈ℤ⁴} sg(k)·Q^{N(k)}`, `Q = e^{−2πx/√27}`,
  `N(k) = 1 + 3p(k₁) + 3p(k₂) + 9p(k₃) + 9p(k₄)` (p = números pentagonais), `sg(k) = ∏(−1)^{kᵢ}`; via o teorema pentagonal do Mathlib.
- `etaL27_dirichlet`, `etaL27_LSeries`: para `Re s > 2`, `etaL27(s) = Σ_k sg(k) N(k)^{−s} = LSeries b s`, com
  `b(n) = Σ_{N(k)=n} sg(k)` (os coeficientes de Fourier de η(3z)²η(9z)²). `etaL27` é a mesma definição da rodada 566.
- `bC_mod`: `b(n) = 0` se `n ≢ 1 (mod 3)`.
- `hEuler_de_coef`: `(∀ n, b(n) = a_n(E27)) → ∀ s, Re s > 2 → etaL27 s = L(E27, s)`, `E27 : y² + y = x³ − 7`.

**[2] Arquivo.** `atk-kernel/ATK/BSDE27Eta20270102.lean`, sha256 `68db9c81887d7a59a62fe2a7946937df2d012ed6eb45b27fabad0d03fe506eb3`, 30 teoremas. Só importa Mathlib.

**[3] Axiomas.** `[propext, Classical.choice, Quot.sound]` em `hEuler_de_coef`, `etaL27_LSeries`, `theta_hasSum`, `bC_mod`.

**[4] Log.** Pino Lean 4.35 / Mathlib 56a0058: OK; leanchecker 0; ATKExtra rc 0; ciclos `0 []`.

**[5] Fatores locais da rodada 566.** Os módulos certificados `NativeFermatInert566`, `NativeFermatLocal566`, `NativeFermatSplitTrace566`, `NativeFermatEtaMellin566` **não reproduzem** a partir do M-private: dependem de `NativeCME32Rank560`, ausente de todo o repositório (não há diretório da rodada 560). A base 551–555 (26 módulos) compila no pino.
Extração só-E27 (as três primeiras sem `fermatChange`/`fermat_minimal_equation`, importando só a base 555) em `docs/DUET/e27_extracao/`, compila sem erro:
| arquivo | sha256 | origem (sha256 do 566) |
|---|---|---|
| E27Inert.lean | 6f3c2291… | 940cb017… |
| E27Local.lean | e88de685… | 27f28b0c… |
| E27SplitTrace.lean | 61d97f7c… | 76db6d6f… |
Dão: `p ≡ 2 (mod 3)` (inclui p = 2): fator `1 + pX²`; `p = 3`: fator `1` (aditiva); `p ≠ 2, 3`: `a_p = −Σ_x χ₂(4x³ − 27)`.

**[6] Conhecido vs novo.** η(3z)²η(9z)² é a forma CM de nível 27 (clássico). Novo: expansão e passagem Mellin → Dirichlet no kernel, sem modularidade nem BSD como hipótese.

**[7] Identidades exatas que faltam** (nenhuma assumida):
- **M1** `∀ n, b(n) = a_n(E27)`. Pelo lado E27 (multiplicativo por construção, fatores acima), equivale a: (a) `b` multiplicativa com `b(p^{k+2}) = b(p)b(p^{k+1}) − p·b(p^k)` para `p ≠ 3` e `b(3^k) = 0` para `k ≥ 1`; (b) `b(p) = 0` para `p ≡ 2 (mod 3)`; (c) `b(p) = −Σ_x χ₂(4x³ − 27)` para `p ≡ 1 (mod 3)`. (a)+(b) é o fato de η(3z)²η(9z)² ser autoforma de Hecke (ou a série theta de um caráter de Hecke de ℚ(√−3)); (c) é a contagem de pontos (a rodada 567 reduz a soma a somas de Jacobi).
- **M2** de `Re s > 2` para `3/2 < Re s ≤ 2` (como pede o consumidor da rodada 566): somabilidade de `Σ a_n n^{−s}` nessa faixa, isto é, a cota de Hasse `|a_p| ≤ 2√p` para E27 (ou a de Ramanujan para `b`).
- **M3** `fermatCurve.LSeries = E27.LSeries` (invariância por mudança de variáveis; `fermat_minimal_equation` da rodada 566 dá o modelo).

**Consumidor B6.** `fermat_B6_and_O6_of_eta_euler` (rodada 566) não reproduz pelo mesmo motivo (falta `NativeCME32Rank560`).

**Autoauditoria.** (1) Sem axioma fora do padrão. (2) Nenhuma conclusão usada como premissa; M1 entra só como hipótese explícita. (3) Sem sorry. (4) `theta`/`etaL27` repetem as definições da rodada 566 (marcado); o resto é novo. (5) Compila sem ciclo.
