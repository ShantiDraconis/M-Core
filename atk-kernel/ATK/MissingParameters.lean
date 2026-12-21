import ATK.JointFunctionals

/-!
# ATK — Parâmetros que faltam, isolados (21/12/2026)

Cada parâmetro é uma estrutura cujo habitante é a testemunha que falta (`WITNESS_REQUIRED`), com
as restrições que o kernel já deriva sobre ele. Nenhum é postulado.
-/

open ATK.Conditional.Riemann ATK.JointFunctionals ATK.UnifiedObligations

namespace ATK.MissingParameters

/-- **K (WITNESS_REQUIRED)**: constante da cota uniforme `D_N ≤ K/log(N+2)` (O1). -/
structure ParamK where
  K : ℝ
  pos : 0 < K
  cota : ∀ N : ℕ, DN N ≤ K / Real.log ((N : ℝ) + 2)

/-- Restrição derivada: `K ≥ D_N · log(N+2)` para todo `N`; em particular `K ≥ D_1 · log 3`
(numericamente ≈ 0,9428 — a referência 2 + γ − log 4π ≈ 0,0462 é só o valor assintótico). -/
theorem K_ge (p : ParamK) (N : ℕ) : DN N * Real.log ((N : ℝ) + 2) ≤ p.K :=
  (le_div_iff₀ (ATK.UnifiedObligations.log_pos_N N)).mp (p.cota N)

/-- Um `ParamK` fecha RH (`rh_de_cota`). -/
theorem rh_de_paramK (p : ParamK) : RiemannHypothesis := rh_de_cota p.pos p.cota

/-- **L (PARAMETER_UNRESOLVED)**: `L = inf_N D_N ∈ [0, D_N]` para todo `N`; o valor exato decide
RH (`rh_unificada`). Cotas no kernel: `0 ≤ L ≤ D_N` (numericamente `D_1500 ≈ 0,0062441`). -/
theorem L_intervalo (N : ℕ) : 0 ≤ L ∧ L ≤ DN N := ⟨L_nonneg, L_le N⟩

/-- **Lei uniforme de Beal (WITNESS_REQUIRED)**: todas as caixas. -/
def LeiBeal : Prop := ∀ B, bealCaixa B

/-- **M de caixas verificadas no kernel**: hoje `4` (`ATK.ObligationChains.caixa4`, módulo
separado); numericamente sem contraexemplo até 60. -/
def caixasNoKernel : ℕ := 4

/-- **Pesos (escolha livre)**: `wᵢ = 1`. -/
def pesos (m : ℕ) : Fin m → ℝ := fun _ => 1

theorem pesos_pos (m : ℕ) (i : Fin m) : 0 < pesos m i := by unfold pesos; norm_num

end ATK.MissingParameters

#print axioms ATK.MissingParameters.K_ge
#print axioms ATK.MissingParameters.rh_de_paramK
#print axioms ATK.MissingParameters.L_intervalo
#print axioms ATK.MissingParameters.pesos_pos
