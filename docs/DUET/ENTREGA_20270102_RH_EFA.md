# Entrega 02/01/2027 — Gabcke tijolos 4b-iii/iv: equação funcional aproximada com resto exato

[1] Enunciado principal (`ATK.RHEFA.efa`): para `N, M ∈ ℕ`, `2πM < δ < 2π(M+1)`, todo `s ≠ 1` com `Γ(1−s) ≠ 0`,

  `ζ(s) = Σ_{n=1}^{N} n^{−s} + χ(s)·Σ_{k=1}^{M} k^{s−1} + Γ(1−s)·e^{−iπs}/(2πi)·H_N δ s`,

com `χ(s) = 2(2π)^{s−1} sin(πs/2) Γ(1−s)` e
`H_N δ s = i∫₀^{2π} exp(s(log δ + iφ))·e^{−Nδe^{iφ}}/(e^{δe^{iφ}}−1) dφ + (e^{2πis}−1)∫_δ^∞ x^{s−1}e^{−Nx}/(eˣ−1) dx`
(função inteira de s, `differentiable_HN_grande`).
Passos:
- `RHRemovivel`: `G = e^{−Nz}/(eᶻ−1) − Σ_{0<|k|≤M} 1/(z − 2πik)`, completada nos polos por `dslope`
  (`φ(w) = 1/(eʷ−1) − 1/w`, `ψ(w) = (e^{−Nw}−1)/w`, `f(z − 2πik) = f(z)`), holomorfa em `0 < |z| < 2π(M+1)`;
  cotas; `decomp`: `K(F_N) − c·J(F_N) = Σ_b R b`.
- `RHEFA.HN_grande` (soma dos pares `R_par`, #543), `c_gammas` (`c(s)Γ((s−1)/2)Γ(1−(s−1)/2) = −4πi e^{iπs} sin(πs/2)`),
  `HN_todo_s` (unicidade analítica em `ℂ∖{1}`), `efa`.

[2] Arquivos:
- `atk-kernel/ATK/RHRemovivel20270102.lean`, SHA-256 `3c2da50849ada3140c7590ad096dcf1243014d4035ebc55cc0c92c430c854576`, 32 teoremas.
- `atk-kernel/ATK/RHEFA20270102.lean`, SHA-256 `9a1f1bfb87b3f0f59b20abe551ce9bc217a74118798b9ed46fa965d5a1472494`, 12 teoremas.

[3] Axiomas: `efa`, `decomp` → [propext, Classical.choice, Quot.sound].

[4] Compilação: pino Lean 4.35 / Mathlib 56a0058, rc 0; leanchecker rc 0 nos dois; ATKExtra rc 0; ciclos 0 [].

[5] Tabela

| ID | Folha | Estado | Consumidor |
|---|---|---|---|
| RH-Gabcke-4 | rh (cota de Gabcke) | CLOSED_MATH (clássico, prova nova no kernel) | tijolo 5: ponto de sela (resto de Riemann–Siegel) |

[6] Conhecido vs novo: equação funcional aproximada com resto exato (Riemann; Siegel 1932; Edwards cap. 7). Nova é a
prova completa no kernel do pino, sem teorema dos resíduos da Mathlib. Não é baixa de folha; `GabckeBound` continua
hipótese: falta a estimativa do resto `H_N` na reta crítica com `N = M = ⌊√(t/2π)⌋`.

[7] Bloqueio mínimo: tijolo 5, estimar `Γ(1−s)e^{−iπs}/(2πi)·H_N δ s` para `s = ½ + it`, `t ≥ 200`, pelo ponto de sela
(deformar o contorno para a reta de inclinação 1 pelo ponto `x = 2πiN`), chegando ao termo `C₀` e ao resto `0,127·t^{−3/4}`.

Autoauditoria: (1) não; (2) não (ζ da Mathlib só aparece como lado direito; a identidade vem da unicidade analítica);
(3) não; (4) não; (5) sim.

Prompt: 02/01 14:07, seguir sem parar até o ponto de sela (contrato das 11 testemunhas).
