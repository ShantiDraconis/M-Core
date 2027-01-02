# Entrega DUET 02/01/2027 — RH, tijolo 5b-ii: integral de Mordell exata

**[1] Enunciado.** `f_p(u) = e^{iπu² + 2πipu}/(e^{2πiu} − 1)`, `p` real, reta `L_{1/2} = {1/2 + r e^{iπ/4}}`:
`mordell : (1 + e^{−2πip}) · ∫_{L_{1/2}} f_p = 1 − e^{iπ/4} e^{−iπp²}`.
Passos: `salto` (`∫_{L_{1/2}} f_p − ∫_{L_{−1/2}} f_p = 1`, via `lint_const` em `f_p − e^{iπu²}/(2πiu)` com a singularidade removida por `dslope` e cota gaussiana na faixa `|Re − Im| < 3/4`), `feq` (`f_p(u) + e^{−2πip} f_p(u+1) = −e^{iπu² + 2πipu}`), `lint_h` (Gauss). Sem teorema dos resíduos.

**[2] Arquivo.** `atk-kernel/ATK/RHMordellExata20270102.lean`, sha256 `db0ef0a8bdbf2a31faf3eb851febeafe2356b26591d9401a2acc1ce1364023e6`, 43 teoremas. Depende de `RHMordell20270102` (#546) e `RHRemovivel20270102` (#544).

**[3] Axiomas.** `[propext, Classical.choice, Quot.sound]`.

**[4] Log.** Pino Lean 4.35 / Mathlib 56a0058: OK; leanchecker 0; ATKExtra rc 0; ciclos `0 []`.

**[5] Tabela.** `mordell`, `salto`, `feq`, `lint_Qf`, `Qf_bound`: CLOSED_MATH (kernel). Folha Gabcke aberta.

**[6] Conhecido vs novo.** Avaliação clássica (Riemann, Siegel 1932). Novo: versão no kernel.

**[7] Bloqueio mínimo.** Identificar C₀(p) = cos(2π(p² − p − 1/16))/cos(2πp) na reta do ponto de sela (tijolo 5b-iii, deformação do contorno de Hankel) e a cota do erro (5b-iv).

**Autoauditoria.** (1) não; (2) não; (3) não, sem sorry; (4) não; (5) compila sem ciclo.
