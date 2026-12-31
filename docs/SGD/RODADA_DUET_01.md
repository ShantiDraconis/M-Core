# Rodada DUET 1 (31/12) — YM Q_k e SGD T01–T04

Pino Lean 4.35.0 / Mathlib 56a0058. Só axiomas padrão; leanchecker saída 0 nos dois módulos.
Nenhuma baixa no registro mestre. Testemunhas 0/11, FINAL_ROOT clássico 0/7.

## YM — `ATK/LEGI/YMRazoesDirecao20261231.lean` (10 declarações)

Q_k = G_{k+1}/G_k com G_k = Σ c_i x_i^k, x_i = e^{-λ_i t}.

- Prova: Q_k é monótona e Q_k ≤ e^{-m t} para todo k (`ratio_le_top`), logo
  m ≤ −log(Q_k)/t (`gap_le_gapEst`), e esses estimadores decrescem até m (`gapEst_antitone`).
  Em k finito, Q_k só certifica cota **superior** da lacuna.
- Detector de circularidade: m₀ ≤ m ⇔ ∀k, Q_k ≤ e^{−m₀ t} (`lower_bound_iff_uniform_ratio`).
  A cota inferior pela rota Q_k é a própria conclusão; precisa vir de fora (coercividade).
- Refutação: lacuna m_N = 1/(N+1) > 0 em toda rede, sem m₀ > 0 uniforme
  (`no_uniform_gap`, `pointwise_gap_not_uniform`); o Q_k recupera m_N exatamente em toda rede
  (`lattice_ratio_exact`). Positividade em cada discretização não dá lacuna no contínuo.
- O que falta para B7/O8: cota uniforme m₀ ≤ m_N, independente de Q_k, mais um modelo
  contínuo fiel. `uniform_gap_passes_to_limit` mostra que a uniformidade é suficiente para o limite.

## SGD T01–T04 — `ATK/SGD/AttackTheorems.lean` (7 declarações)

Origem: frente ChatGPT (31/12 01:26), formalizado e compilado aqui.

- T01 `accumulated_dissipation`, `dissipation_tendsto_zero`: D_N ≤ D_0·exp(−ΣC_n); ΣC = ∞ ⇒ D_N → 0.
  O caso concreto já estava no kernel (`GramSchur.rh_de_minorante_blocos`, `schur_budget`).
- T02 `schur_gain_lower`: r = S y, ⟪x,Sx⟫ ≤ Λ‖x‖² ⇒ ‖r‖² ≤ Λ·⟪y,r⟫ (Δ = r*S⁻¹r ≥ ‖r‖²/Λ), sem inversa.
- T02' `schur_complement_le`: x(C − BᵀA⁻¹B)x ≤ xCx para A definida positiva.
- T03 `cover_exclusion`; T04 `strongly_monotone_unique`.

## Aplicação de T02 aos blocos de Báez-Duarte (frente Burnol)

- Cota superior de λ_max(S): **independente de RH**. Pelo T02', λ_max(S) ≤ λ_max(C), e C é o bloco
  da matriz de Gram de Vasyunin (entradas explícitas). Não usa zeros de ζ.
- Cota inferior de ‖r‖² (correlação do resíduo D_N com as novas funções): **não independente**.
  Qualquer cota ‖r_j‖² ≥ a_j·Λ_j·D_{K_j} com Σa_j = ∞ implica RH
  (`GramSchur.rh_of_block_energy` + T02). Logo é pelo menos tão forte quanto RH. No bloco escalar
  T02 é exato (Λ = s_N, Δ = u_N²/s_N) e a condição vira Σ u²/(s·D) = ∞, que já implica RH
  (`rh_of_schur_unbounded`). A recíproca (RH ⇒ essa cota) não está provada; em bloco maior T02 perde
  o fator de condicionamento de S, então a rota é estritamente suficiente.
- Conclusão: T02 não remove a hipótese aberta; desloca-a para uma cota inferior do resíduo
  que é o núcleo de RH. Fica registrada como tentativa, sem baixa.
