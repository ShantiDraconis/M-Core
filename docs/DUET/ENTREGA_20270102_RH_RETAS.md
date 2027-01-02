# Entrega DUET 02/01/2027 — RH, tijolo 5b-i: integrais em retas inclinadas

**[1] Enunciado.** `e = e^{iπ/4}`, `Lint c φ = ∫_ℝ φ(c + re)·e dr`.
- `gauss_linha`: `Lint c (e^{iπv²+bv}) = e·e^{ib²/(4π)}`.
- `psi_pos` / `psi_neg`: `Lint (±c) (e^{iπv²}/v) = ±πi` para `c > 0` (Fubini + Gauss, sem teorema dos resíduos).
- `lint_const`: numa faixa `a' < Re z − Im z < b'` onde `φ` é holomorfa e `‖φ z‖ ≤ C e^{−κ (Im z)²}`, `Lint a φ = Lint b φ`.

**[2] Arquivo.** `atk-kernel/ATK/RHMordell20270102.lean`, sha256 `6174f5a60d12dd4cc7c1d915c81cd8b34e16d3f6699fd5c637e92c6374499e6d`, 24 teoremas.

**[3] Axiomas.** `[propext, Classical.choice, Quot.sound]`.

**[4] Log.** Pino Lean 4.35 / Mathlib 56a0058: OK; leanchecker 0; ATKExtra rc 0; ciclos `0 []`.

**[5] Tabela.** Todos CLOSED_MATH (kernel), ferramentas; nenhuma folha baixada.

**[6] Conhecido vs novo.** Fatos clássicos; novo é a versão no kernel.

**[7] Bloqueio mínimo.** Próximo: integral de Mordell exata (termo C₀) usando `lint_const` e `psi_pos`.

**Autoauditoria.** (1) não; (2) não; (3) não, sem sorry; (4) não; (5) compila sem ciclo.
