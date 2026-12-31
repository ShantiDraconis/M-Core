import Mathlib.Data.ENNReal.Basic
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

namespace ATK.Obstrucoes
universe u
open ATK.Conditional.NavierStokes

noncomputable def enstrophyEnvelope (M : NSModel.{u}) (d : M.Data) (T : ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Ico (0 : ℝ) T, ENNReal.ofReal (M.enstrophy d t)

theorem envelope_bounds (M : NSModel.{u}) (d : M.Data) (T : ℝ) :
    0 ≤ enstrophyEnvelope M d T ∧ enstrophyEnvelope M d T ≤ ⊤ :=
  ⟨zero_le _, le_top⟩

/-- Preserve the actual quantitative upper bound, not only finiteness. -/
theorem envelope_exact_upper (M : NSModel.{u}) (d : M.Data) (T C : ℝ)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) T, M.enstrophy d t ≤ C) :
    enstrophyEnvelope M d T ≤ ENNReal.ofReal C :=
  iSup_le fun t => ENNReal.ofReal_le_ofReal (h t.val t.property)

theorem envelope_exact_lower (M : NSModel.{u}) (d : M.Data) (T t : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) T) :
    ENNReal.ofReal (M.enstrophy d t) ≤ enstrophyEnvelope M d T := by
  unfold enstrophyEnvelope
  exact le_iSup (fun s : Set.Ico (0 : ℝ) T => ENNReal.ofReal (M.enstrophy d s)) ⟨t, ht⟩

theorem envelope_finite_of_bound (M : NSModel.{u}) (d : M.Data) (T C : ℝ)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) T, M.enstrophy d t ≤ C) :
    enstrophyEnvelope M d T < ⊤ :=
  lt_of_le_of_lt (envelope_exact_upper M d T C h) ENNReal.ofReal_lt_top

theorem exact_gap_margin (delta : ℝ) (h : 0 < delta) :
    0 < ENNReal.ofReal delta ∧ ENNReal.ofReal delta < ⊤ :=
  ⟨ENNReal.ofReal_pos.mpr h, ENNReal.ofReal_lt_top⟩

end ATK.Obstrucoes

#print axioms ATK.Obstrucoes.envelope_finite_of_bound
#print axioms ATK.Obstrucoes.exact_gap_margin

#print axioms ATK.Obstrucoes.envelope_exact_upper
#print axioms ATK.Obstrucoes.envelope_exact_lower
