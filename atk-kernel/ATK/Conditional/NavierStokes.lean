import Mathlib.Data.EReal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs

/-!
# Condicional — Navier–Stokes 3D (enunciado de Clay, caso A: ℝ³, sem força)

A Mathlib não tem teoria de soluções de Navier–Stokes; o enunciado é relativo a um
`NSModel` (fidelidade: PARAMÉTRICA).

Forma condicional:

  `EnstrophyBlowupCriterion M → EnstrophyAPrioriBound M → ClayStatementA M`

* `EnstrophyBlowupCriterion` (PONTE; Leray 1934 + teoria local clássica): se a solução
  suave não é global, existe T > 0 até onde ela existe e a enstrofia ‖∇u‖²₂ é ilimitada
  em [0, T).
* `EnstrophyAPrioriBound` (ABERTA): enquanto a solução suave existe em [0, T), a enstrofia
  é limitada lá. A rota interna G5 do lane (`ActualNSToSignedGainCore`, S ≤ θνz + C·y²) foi
  REFUTADA em 12/10/2026 por escala (M-Core, branch `fix/ns-scaling-false`, `ns_19_false`):
  só a cota cúbica sobrevive, e ela dá regularidade local. A comparação de Riccati em
  `ATK.NavierStokes` também é só local. A hipótese continua aberta.
-/

namespace ATK.Conditional.NavierStokes

universe u

/-- Interface do problema. -/
structure NSModel where
  /-- dados iniciais u₀ -/
  Data : Type u
  /-- u₀ suave, div u₀ = 0, decaimento de Schwartz -/
  Admissible : Data → Prop
  /-- a solução suave existe em [0, T) -/
  SmoothOn : Data → ℝ → Prop
  /-- existe solução suave global com energia limitada -/
  GlobalSmooth : Data → Prop
  /-- y(t) = ‖∇u(t)‖²₂ -/
  enstrophy : Data → ℝ → ℝ

/-- Enunciado-alvo (Clay, caso A). -/
def ClayStatementA (M : NSModel.{u}) : Prop :=
  ∀ u₀, M.Admissible u₀ → M.GlobalSmooth u₀

/-- PONTE: critério clássico de explosão da enstrofia. -/
def EnstrophyBlowupCriterion (M : NSModel.{u}) : Prop :=
  ∀ u₀, M.Admissible u₀ → ¬ M.GlobalSmooth u₀ →
    ∃ T : ℝ, 0 < T ∧ M.SmoothOn u₀ T ∧ ∀ B : ℝ, ∃ t ∈ Set.Ico 0 T, B < M.enstrophy u₀ t

open Set

noncomputable def enstrophySup (M : NSModel.{u}) (u₀ : M.Data) (T : ℝ) : EReal :=
  sSup (insert 0 {x | ∃ t ∈ Ico 0 T, x = (M.enstrophy u₀ t : EReal)})
theorem enstrophySup_nonneg (M : NSModel.{u}) (u₀ : M.Data) (T : ℝ) : 0 ≤ enstrophySup M u₀ T :=
  le_sSup (mem_insert _ _)
theorem enstrophySup_finite_iff (M : NSModel.{u}) (u₀ : M.Data) (T : ℝ) :
    enstrophySup M u₀ T < ⊤ ↔ ∃ B : ℝ, ∀ t ∈ Ico 0 T, M.enstrophy u₀ t ≤ B := by
  constructor
  · intro h
    refine ⟨(enstrophySup M u₀ T).toReal,fun t ht => ?_⟩
    apply EReal.coe_le_coe_iff.mp
    have hmem : (M.enstrophy u₀ t : EReal) ∈ insert 0 {x | ∃ q ∈ Ico 0 T, x = (M.enstrophy u₀ q : EReal)} := mem_insert_of_mem _ ⟨t,ht,rfl⟩
    exact (le_sSup hmem).trans (EReal.le_coe_toReal h.ne)
  · rintro ⟨B,hB⟩
    apply lt_of_le_of_lt _ (EReal.coe_lt_top (max 0 B))
    apply sSup_le
    intro x hx
    rcases mem_insert_iff.mp hx with rfl|⟨t,ht,rfl⟩
    · exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
    · exact EReal.coe_le_coe_iff.mpr ((hB t ht).trans (le_max_right _ _))

/-- Positive infinity is exact unboundedness; not an unclassified null. -/
theorem enstrophySup_top_iff (M : NSModel.{u}) (u₀ : M.Data) (T : ℝ) :
    enstrophySup M u₀ T = ⊤ ↔ ∀ B : ℝ, ∃ t ∈ Ico 0 T, B < M.enstrophy u₀ t := by
  constructor
  · intro h B
    by_contra! hh
    have hlt : enstrophySup M u₀ T < ⊤ :=
      (enstrophySup_finite_iff M u₀ T).mpr ⟨B, hh⟩
    exact hlt.ne h
  · intro h
    by_contra hh
    obtain ⟨B, hB⟩ := (enstrophySup_finite_iff M u₀ T).mp (lt_top_iff_ne_top.mpr hh)
    obtain ⟨t, ht, hlt⟩ := h B
    exact (not_lt_of_ge (hB t ht)) hlt

/-- B3 now uses the exact positive infinity of the original enstrophy envelope. -/
def EnstrophyBlowupCriterionQ (M : NSModel.{u}) : Prop :=
  ∀ u₀, M.Admissible u₀ → ¬ M.GlobalSmooth u₀ →
    ∃ T : ℝ, 0 < T ∧ M.SmoothOn u₀ T ∧ enstrophySup M u₀ T = ⊤

theorem EnstrophyBlowupCriterion_iff_classical (M : NSModel.{u}) :
    EnstrophyBlowupCriterionQ M ↔ EnstrophyBlowupCriterion M := by
  constructor
  · intro h u hu hg
    obtain ⟨T,hT,hS,hI⟩ := h u hu hg
    exact ⟨T,hT,hS,(enstrophySup_top_iff M u T).mp hI⟩
  · intro h u hu hg
    obtain ⟨T,hT,hS,hI⟩ := h u hu hg
    exact ⟨T,hT,hS,(enstrophySup_top_iff M u T).mpr hI⟩

/-- HIPÓTESE ABERTA: cota a priori da enstrofia. -/
def EnstrophyAPrioriBound (M : NSModel.{u}) : Prop :=
  ∀ u₀, M.Admissible u₀ → ∀ T : ℝ, 0 < T → M.SmoothOn u₀ T →
    ∃ B : ℝ, ∀ t ∈ Set.Ico 0 T, M.enstrophy u₀ t ≤ B

/-- O3: internal exact extended-real finitude, with all original qualifiers. -/
def EnstrophyAPrioriBoundQ (M : NSModel.{u}) : Prop :=
  ∀ u₀, M.Admissible u₀ → ∀ T : ℝ, 0 < T → M.SmoothOn u₀ T → enstrophySup M u₀ T < ⊤

theorem EnstrophyAPrioriBound_iff_real (M : NSModel.{u}) : EnstrophyAPrioriBoundQ M ↔
    ∀ u₀, M.Admissible u₀ → ∀ T : ℝ, 0 < T → M.SmoothOn u₀ T → ∃ B : ℝ, ∀ t ∈ Ico 0 T, M.enstrophy u₀ t ≤ B := by
  constructor
  · intro h u₀ hu T hT hS
    exact (enstrophySup_finite_iff M u₀ T).mp (h u₀ hu T hT hS)
  · intro h u₀ hu T hT hS
    exact (enstrophySup_finite_iff M u₀ T).mpr (h u₀ hu T hT hS)

/-- **Condicional Navier–Stokes.** -/
theorem ns_conditional {M : NSModel.{u}}
    (hBridge : EnstrophyBlowupCriterion M) (hOpen : EnstrophyAPrioriBound M) :
    ClayStatementA M := by
  intro u₀ hu
  by_contra hg
  obtain ⟨T, hT, hS, hblow⟩ := hBridge u₀ hu hg
  obtain ⟨B, hB⟩ := hOpen u₀ hu T hT hS
  obtain ⟨t, ht, hlt⟩ := hblow B
  exact absurd (hB t ht) (not_le.mpr hlt)

/-- **Condicional Navier–Stokes.** -/
theorem ns_conditionalQ {M : NSModel.{u}}
    (hBridge : EnstrophyBlowupCriterionQ M) (hOpen : EnstrophyAPrioriBoundQ M) :
    ClayStatementA M := by
  intro u₀ hu
  by_contra hg
  obtain ⟨T, hT, hS, hblow⟩ := (EnstrophyBlowupCriterion_iff_classical M).mp hBridge u₀ hu hg
  obtain ⟨B, hB⟩ := (enstrophySup_finite_iff M u₀ T).mp (hOpen u₀ hu T hT hS)
  obtain ⟨t, ht, hlt⟩ := hblow B
  exact absurd (hB t ht) (not_le.mpr hlt)

end ATK.Conditional.NavierStokes

#print axioms ATK.Conditional.NavierStokes.ns_conditional

#print axioms ATK.Conditional.NavierStokes.enstrophySup_nonneg
#print axioms ATK.Conditional.NavierStokes.enstrophySup_finite_iff
#print axioms ATK.Conditional.NavierStokes.EnstrophyAPrioriBound_iff_real

#print axioms ATK.Conditional.NavierStokes.enstrophySup_top_iff

#print axioms ATK.Conditional.NavierStokes.EnstrophyBlowupCriterion_iff_classical
