import ATK.GramExato
import ATK.ContracaoDN
import ATK.ZeroInfinityDuality
import ATK.SymmetricDissipation
import ATK.RHCaptureAlgebra
import ATK.DiscreteLoss
import ATK.LogarithmicLoss
import ATK.RHThresholdGain
import ATK.RHCaptureAsymptotic
import ATK.ZeroClasses.BDSemPotencia
import ATK.ContracaoMultiescala

/-!
# FINAL_ROOT — fronteira de `D_N` (campo `rh`): o que já está provado e o que falta

`D_N = DN N` é o resíduo de Nyman–Beurling/Báez-Duarte do `atk-kernel`
(`ATK.Conditional.Riemann.DN`), na normalização de `ATK.GramExato`: `‖χ‖² = 1`,
`G₁₁ = ∫_0^∞ {1/t}² dt = log(2π) − γ` e `D₁ = 1 − (1 − γ)²/(log 2π − γ) ≈ 0,858212`.

Este módulo reexporta as **provas incondicionais** dessa fronteira, já no kernel, e acrescenta
duas identidades de reciprocidade (`incremento_inverso`, `telescopia_inversa`). Nenhuma delas
prova `D_N → 0`: essa é a obrigação aberta, equivalente a RH pela ponte de Báez-Duarte.

| grupo | resultado | módulo |
|---|---|---|
| valores exatos | `∫_0^1 {1/x}² = log 2π − γ − 1`, `∫_0^∞ {1/t}² = log 2π − γ`, `D₁` | `ATK.GramExato` |
| reciprocidade `D·T = 1` | limiar recíproco; `D → 0 ⟺ 1/D → ∞`; incremento e telescopia de `T` | `ZeroInfinityDuality`, aqui |
| perdas | perda discreta, reconstrução multiplicativa, perda logarítmica e telescopia | `DiscreteLoss`, `LogarithmicLoss` |
| captura quadrática | `d − b²/s` é o mínimo de `d − 2by + sy²` (passo de Schur) | `RHCaptureAlgebra` |
| critério de ganho | `D → 0 ⟺ ganho uniforme`; cauda `∑ (D_{N+k} − D_{N+k+1}) = D_N − D_∞` | `ATK.GramExato` |
| ganho por limiar | `ThresholdGain ⟺ D_N → 0`; `ThresholdGain ⇒ RH`; captura divergente ⇒ `d → 0` | `RHThresholdGain`, `RHCaptureAsymptotic` |
| obstruções | contração geométrica impossível (também sem o piso citado); amostra finita não decide; `D_N` não é `O(N^{−δ})` | `ATK.ContracaoDN`, `ATK.ZeroClasses.BDSemPotencia` |
| escala do quadrado | `D_{N²} ≤ q D_N` (`q < 1`) ⇒ `D_N → 0` ⇒ RH; com piso log, `q ≥ 1/2` | `ATK.ContracaoMultiescala` |
| pontes para RH | `inf D = 0 ⇒ RH`; cota log uniforme ⇒ RH; perda relativa ilimitada ⇒ RH | `ATK.BaezDuarteBridge` |

Compilação: `lake build FINAL_ROOT_DN` (alvo próprio). Sem `sorry`, `admit`, `axiom` nem
`native_decide`.
-/

namespace FINAL_ROOT.FronteiraDN

/-! ## Valores exatos (normalização do kernel) -/

/-- `∫_0^1 {1/x}² dx = log(2π) − γ − 1`. -/
alias integral_fr_sq_0_1 := ATK.GramExato.integral_Ioc_fr_sq
/-- `∫_0^∞ {1/t}² dt = log(2π) − γ` (`G₁₁`). -/
alias integral_fr_sq_0_inf := ATK.GramExato.integral_Ioi_zero_fr_sq
/-- `0 < log(2π) − γ`. -/
alias log_dois_pi_menos_gamma_pos := ATK.GramExato.log_two_pi_sub_gamma_pos
/-- `D₁ = 1 − (1 − γ)²/(log 2π − γ)`. -/
alias D_um := ATK.GramExato.DN_um
/-- `D₀ = 1` (`‖χ‖² = 1`). -/
alias D_zero := ATK.RiemannFaithful.DN_zero_eq_one

/-! ## Reciprocidade `D · T = 1` -/

alias limiar_reciproco := ATK.ZeroInfinityDuality.reciprocal_threshold
/-- Para `D > 0`: `D → 0` ⟺ `1/D → ∞`. -/
alias dualidade_zero_infinito := ATK.ZeroInfinityDuality.bilateral
alias coexistencia := ATK.ZeroInfinityDuality.coexistence

/-- **Incremento inverso**: `T_{n+1} − T_n = (D_n − D_{n+1}) / (D_n D_{n+1})`, com `T = 1/D`. -/
theorem incremento_inverso (D : ℕ → ℝ) (n : ℕ) (h0 : D n ≠ 0) (h1 : D (n + 1) ≠ 0) :
    1 / D (n + 1) - 1 / D n = (D n - D (n + 1)) / (D n * D (n + 1)) := by
  rw [div_sub_div _ _ h1 h0]
  ring

/-- **Telescopia inversa**: `T_N = T_0 + ∑_{n<N} (D_n − D_{n+1}) / (D_n D_{n+1})`. -/
theorem telescopia_inversa (D : ℕ → ℝ) (hD : ∀ n, D n ≠ 0) (N : ℕ) :
    1 / D N = 1 / D 0 + ∑ n ∈ Finset.range N, (D n - D (n + 1)) / (D n * D (n + 1)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih,
      ← incremento_inverso D k (hD k) (hD (k + 1))]
    ring

/-! ## Perdas e captura -/

alias perda_passo := ATK.DiscreteLoss.step
/-- `D_N = D_0 ∏_{n<N} (1 − perda_n)`. -/
alias reconstrucao_multiplicativa := ATK.DiscreteLoss.product_reconstruction
alias perda_log_inferior := ATK.LogarithmicLoss.lower
alias perda_log_superior := ATK.LogarithmicLoss.upper
/-- `∑_{n<N} log(D_n / D_{n+1}) = log(D_0 / D_N)`. -/
alias telescopia_log := ATK.LogarithmicLoss.telescoping
alias dissipacao_simetrica_inferior := ATK.SymmetricDissipation.lower
alias dissipacao_simetrica_superior := ATK.SymmetricDissipation.upper
alias dissipacao_simetrica_reconstrucao := ATK.SymmetricDissipation.reconstruction
/-- Passo de Schur: `d − b²/s ≤ d − 2by + sy²`. -/
alias captura_quadratica := ATK.RHCaptureAlgebra.quadratic_capture
alias captura_quadratica_atingida := ATK.RHCaptureAlgebra.quadratic_capture_attained
alias captura_relativa_passo := ATK.RHCaptureAlgebra.relative_capture_step
/-- `d_n ≤ d_0 · exp(−∑_{k<n} a_k)` quando `d_{n+1} = d_n (1 − a_n)`. -/
alias captura_finita := ATK.RHCaptureAlgebra.finite_capture_bound

/-- Exclusão de piso para o `D_N` concreto: `L ≤ D_n` para todo `n` dá
`L · ∑_{n<N} (1 − D_{n+1}/D_n) ≤ D_0 − D_N`. -/
alias exclusao_de_piso_DN := ATK.RiemannConcrete.DN_relative_loss_bound

/-- **Exclusão de piso para qualquer sequência antítona com piso positivo**:
`∑_{k<n} (1 − D_{k+1}/D_k) ≤ (D_0 − D_n)/L`. Uma perda relativa acumulada ilimitada exclui,
portanto, todo piso positivo. -/
theorem exclusao_de_piso (D : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (hD : ∀ k, L ≤ D k)
    (hmono : ∀ k, D (k + 1) ≤ D k) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 - D (k + 1) / D k) ≤ (D 0 - D n) / L := by
  have hterm : ∀ k, 1 - D (k + 1) / D k ≤ (D k - D (k + 1)) / L := by
    intro k
    have hDk : 0 < D k := lt_of_lt_of_le hL (hD k)
    have h1 : 1 - D (k + 1) / D k = (D k - D (k + 1)) / D k := by
      rw [sub_div, div_self (ne_of_gt hDk)]
    rw [h1]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hmono k)) hL (hD k)
  calc ∑ k ∈ Finset.range n, (1 - D (k + 1) / D k)
      ≤ ∑ k ∈ Finset.range n, (D k - D (k + 1)) / L :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (D 0 - D n) / L := by
      rw [← Finset.sum_div, Finset.sum_range_sub' D n]

/-! ## Critério de ganho e cauda -/

alias cauda := ATK.GramExato.cauda
alias D_infinito_eq := ATK.GramExato.dInf_eq
alias tende_zero_iff_ganho := ATK.GramExato.tende_zero_iff_ganho
alias ganho_estrito_nao_basta := ATK.GramExato.ganho_estrito_nao_basta

/-! ## Ganho por limiar (cadeia de captura de 2026-12-16) -/

/-- `∀ ε > 0, ∃ δ > 0, ∀ N, ε ≤ D_N → ∃ M > N, D_M ≤ D_N − δ`. -/
abbrev GanhoLimiar : Prop := ATK.RHThresholdGain.ThresholdGain
alias ganho_iff_zero := ATK.RHThresholdGain.gain_iff_zero
alias rh_de_ganho := ATK.RHThresholdGain.rh_of_gain
alias ganho_iff_dissipacao := ATK.RHThresholdGain.gain_iff_dissipation
/-- Captura relativa divergente leva o resíduo a zero. -/
alias tende_zero_de_captura_divergente := ATK.RHCaptureAsymptotic.tendsto_of_divergent_capture
alias passo_relativo_concreto := ATK.RHCaptureAsymptotic.concrete_relative_step

/-! ## Obstruções (refutações de rotas) -/

alias contracao_impossivel := ATK.ContracaoDN.contracao_impossivel
alias amostra_finita_nao_decide := ATK.ContracaoDN.amostra_finita_nao_decide
/-- Sem hipótese: não existe `q < 1` com `D_{2N} ≤ q D_N` a partir de algum `N₀`. -/
alias contracao_impossivel_incondicional := ATK.ZeroClasses.BDSemPotencia.contracao_impossivel_incond
/-- Sem hipótese: para nenhum `δ > 0` vale `D_N ≤ K N^{−δ}` para todo `N ≥ 1`. -/
alias sem_lei_de_potencia := ATK.ZeroClasses.BDSemPotencia.DN_sem_potencia

/-- **Nenhuma expansão `D(x) = c₁/x + c₂/x² + ⋯` (termo constante nulo) majora `D_N`**: não existe
`C` com `D_N ≤ C/N` para todo `N ≥ 1`. Logo uma expansão em potências de `1/x` só é compatível
com `D_N` se o termo constante for positivo, e então `D_N` não tende a zero. -/
theorem sem_expansao_em_potencias (C : ℝ) :
    ¬ ∀ N : ℕ, 1 ≤ N → ATK.Conditional.Riemann.DN N ≤ C / (N : ℝ) := by
  intro h
  apply ATK.ZeroClasses.BDSemPotencia.DN_sem_potencia (δ := 1) one_pos
  refine ⟨C, fun N hN => ?_⟩
  rw [Real.rpow_neg_one]
  calc ATK.Conditional.Riemann.DN N ≤ C / (N : ℝ) := h N hN
    _ = C * (N : ℝ)⁻¹ := div_eq_mul_inv C (N : ℝ)

/-- **Ordem de potência do `D_N` concreto é nula**: não existe `λ > 0` com
`D_{2N} ≤ 2^{−λ} D_N` a partir de algum `N₀` (equivalente a `log(D_N/D_{2N})/log 2 ≥ λ`).
O primeiro parâmetro `p` da hierarquia `D ≍ N^{−p} (log N)^{−q} ⋯` é zero no sentido do `liminf`;
sem hipótese, por `contracao_impossivel_incondicional`. -/
theorem ordem_potencia_nula :
    ¬ ∃ lam : ℝ, 0 < lam ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ATK.Conditional.Riemann.DN (2 * N) ≤ (2 : ℝ) ^ (-lam) * ATK.Conditional.Riemann.DN N := by
  rintro ⟨lam, hlam, N₀, h⟩
  exact ATK.ZeroClasses.BDSemPotencia.contracao_impossivel_incond
    ⟨(2 : ℝ) ^ (-lam), Real.rpow_nonneg (by norm_num) _,
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith), N₀, h⟩

/-! ## Escala do quadrado `N ↦ N²` (janela aberta `1/2 ≤ q < 1`) -/

/-- `D_{N²} ≤ q D_N` para `N ≥ N₀` dá `D_{M^(2^k)} ≤ q^k D_M`. -/
alias iteracao_quadrado := ATK.ContracaoMultiescala.iter_quadrado
alias tende_zero_de_quadrado := ATK.ContracaoMultiescala.tendsto_zero_de_quadrado
/-- `0 ≤ q < 1` e `D_{N²} ≤ q D_N` a partir de `N₀` ⇒ RH. -/
alias rh_de_contracao_quadrado := ATK.ContracaoMultiescala.riemann_de_contracao_quadrado
/-- Com um piso `D_N ≥ c/log(N+2)`, toda contração por quadrado tem `q ≥ 1/2`. -/
alias quadrado_exige_meio := ATK.ContracaoMultiescala.quadrado_exige_meio

/-! ## Pontes para RH (condicionais à obrigação aberta) -/

alias rh_de_inf_zero := ATK.BaezDuarteBridge.riemann_of_iInf_zero
alias rh_de_cota_log := ATK.BaezDuarteBridge.riemann_of_uniformLogBound
alias rh_de_perda_relativa_ilimitada := ATK.BaezDuarteBridge.riemann_of_unbounded_relative_loss
alias rh_de_contracao := ATK.ContracaoDN.riemann_de_contracao
alias tende_zero_iff_D_infinito := ATK.DInfinito.dInf_eq_zero_iff
alias rh_de_D_infinito := ATK.DInfinito.rh_of_dInf_eq_zero

end FINAL_ROOT.FronteiraDN

#print axioms FINAL_ROOT.FronteiraDN.incremento_inverso
#print axioms FINAL_ROOT.FronteiraDN.telescopia_inversa
#print axioms FINAL_ROOT.FronteiraDN.exclusao_de_piso
#print axioms FINAL_ROOT.FronteiraDN.exclusao_de_piso_DN
#print axioms FINAL_ROOT.FronteiraDN.D_zero
#print axioms FINAL_ROOT.FronteiraDN.integral_fr_sq_0_1
#print axioms FINAL_ROOT.FronteiraDN.integral_fr_sq_0_inf
#print axioms FINAL_ROOT.FronteiraDN.D_um
#print axioms FINAL_ROOT.FronteiraDN.dualidade_zero_infinito
#print axioms FINAL_ROOT.FronteiraDN.reconstrucao_multiplicativa
#print axioms FINAL_ROOT.FronteiraDN.telescopia_log
#print axioms FINAL_ROOT.FronteiraDN.captura_quadratica
#print axioms FINAL_ROOT.FronteiraDN.captura_finita
#print axioms FINAL_ROOT.FronteiraDN.cauda
#print axioms FINAL_ROOT.FronteiraDN.tende_zero_iff_ganho
#print axioms FINAL_ROOT.FronteiraDN.ganho_iff_zero
#print axioms FINAL_ROOT.FronteiraDN.rh_de_ganho
#print axioms FINAL_ROOT.FronteiraDN.tende_zero_de_captura_divergente
#print axioms FINAL_ROOT.FronteiraDN.contracao_impossivel
#print axioms FINAL_ROOT.FronteiraDN.amostra_finita_nao_decide
#print axioms FINAL_ROOT.FronteiraDN.sem_lei_de_potencia
#print axioms FINAL_ROOT.FronteiraDN.sem_expansao_em_potencias
#print axioms FINAL_ROOT.FronteiraDN.ordem_potencia_nula
#print axioms FINAL_ROOT.FronteiraDN.rh_de_contracao_quadrado
#print axioms FINAL_ROOT.FronteiraDN.quadrado_exige_meio
#print axioms FINAL_ROOT.FronteiraDN.rh_de_inf_zero
#print axioms FINAL_ROOT.FronteiraDN.rh_de_cota_log
#print axioms FINAL_ROOT.FronteiraDN.rh_de_perda_relativa_ilimitada
