import ATK.Conditional.NavierStokes
import ATK.Conditional.YangMills

/-!
# Espaços de obstrução de Navier–Stokes e Yang–Mills (separado de `ATK.Obstrucoes`)

Mesmo padrão de `ATK.Obstrucoes`: enunciado ⟺ obstrução vazia; um habitante da obstrução é uma refutação.
Separado porque estes dois condicionais importam `Mathlib.Basic.Real.Basic`, ainda não compilado pela auditoria direta.
-/

namespace ATK.Obstrucoes

universe u v w

section NS
open ATK.Conditional.NavierStokes

/-- Obstrução de Navier–Stokes: dado admissível sem solução suave global. -/
def ObstrucaoNS (M : NSModel.{u}) : Prop :=
  ∃ u₀, M.Admissible u₀ ∧ ¬ M.GlobalSmooth u₀

theorem ns_iff_sem_obstrucao (M : NSModel.{u}) : ClayStatementA M ↔ ¬ ObstrucaoNS M := by
  constructor
  · rintro h ⟨u₀, hA, hG⟩
    exact hG (h u₀ hA)
  · intro h u₀ hA
    by_contra hG
    exact h ⟨u₀, hA, hG⟩

end NS

section YM
open ATK.Conditional.YangMills

/-- Obstrução de Yang–Mills: grupo compacto simples sem teoria quântica com lacuna positiva. -/
def ObstrucaoYM (M : YMModel.{u, v, w}) : Prop :=
  ∃ G, M.CompactSimple G ∧ ∀ T, M.IsQuantumYM G T → ∀ Δ : ℝ, 0 < Δ → ¬ M.GapAtLeast T Δ

theorem ym_iff_sem_obstrucao (M : YMModel.{u, v, w}) : ClayYM M ↔ ¬ ObstrucaoYM M := by
  constructor
  · rintro h ⟨G, hG, hno⟩
    obtain ⟨T, hT, Δ, hΔ, hgap⟩ := h G hG
    exact hno T hT Δ hΔ hgap
  · intro h G hG
    by_contra hno
    exact h ⟨G, hG, fun T hT Δ hΔ hgap => hno ⟨T, hT, Δ, hΔ, hgap⟩⟩

end YM

end ATK.Obstrucoes
