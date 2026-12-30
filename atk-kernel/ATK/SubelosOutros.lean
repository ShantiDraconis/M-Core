import ATK.TerminalObligationAudit
import ATK.ModeloPNP

/-!
# Subelos de NS, P vs NP, YM, BSD e Hodge

Mesma regra de `ATK.SubelosRH`: decompor `Pᵢ` numa família `(∀ j, Gⱼ) ↔ Pᵢ` com `Pᵢ → Gⱼ`.
Para os cinco, a decomposição natural é pelo objeto quantificado (dado inicial, grupo, curva,
variedade e grau); o que já está provado no kernel é pouco e vai dito em cada seção.

* **NS**: `NSReal ↔ ∀ ν > 0, ∀ u₀, NSDado ν u₀`; provado `NSDado ν 0` (repouso).
* **P vs NP**: é existencial (`∃ L ∈ NP, L ∉ P`, `pne_np_iff`). Cada candidato `L₀ ∈ NP` com
  `L₀ ∉ P` basta; a decomposição em ∀ só existe depois de fixar `L₀` NP-completo (Cook–Levin, fora
  do `ATKExtra`).
* **YM (forma OS)**: `YM_OS ↔ ∀ N G, YMGrupo N G`. Nenhum grupo provado.
* **BSD**: `ClayBSDCompleto ↔ ∀ E elíptica, BSDCurva E`. Nenhuma curva provada no kernel.
* **Hodge**: `HodgeOficial C ↔ ∀ V p, HodgeGrau C V p`. Nenhum grau provado (as construções `C`
  são abstratas; Lefschetz (1,1) é publicado e PROOF_REQUIRED).
-/

open MeasureTheory Set
open scoped ContDiff

namespace ATK.SubelosOutros

/-! ## NS -/

open ATK.LigacaoNS in
/-- NS (A) para um dado `u₀` e viscosidade `ν`. -/
def NSDado (ν : ℝ) (u₀ : SchwartzMap E3 E3) : Prop :=
  (∀ x, div u₀ x = 0) → ∃ U P, SolucaoGlobal ν u₀ U P

theorem ns_iff : ATK.ClosedMathReal.NSReal ↔ ∀ ν : ℝ, 0 < ν → ∀ u₀, NSDado ν u₀ := Iff.rfl

open ATK.LigacaoNS in
theorem dX_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Fin 3) :
    dX j (fun _ : E3 => (0 : V)) = fun _ => 0 := by
  funext x; simp [dX]

open ATK.LigacaoNS in
theorem fatia_zero {W : Type*} [Zero W] (t : ℝ) : fatia (fun _ : E3 × ℝ => (0 : W)) t = fun _ => 0 :=
  rfl

open ATK.LigacaoNS in
/-- **Subelo provado**: o repouso `U ≡ 0`, `P ≡ 0` é solução global para o dado nulo. -/
theorem nsDado_zero (ν : ℝ) : NSDado ν 0 := by
  intro _
  refine ⟨fun _ => 0, fun _ => 0, contDiffOn_const, contDiffOn_const, fun x => rfl, ?_, ?_, ?_⟩
  · intro x t _
    simp only [NSEq, conv, lap, grad, fatia_zero, dX_zero]
    simp
  · intro x t _
    simp only [div, fatia_zero, dX_zero]
    simp
  · exact ⟨0, fun t _ => ⟨by simp, by simp⟩⟩

/-! ## P vs NP -/

open ATK.LigacaoPNP in
/-- `P ≠ NP` é existencial: algum `L ∈ NP` fora de `P`. -/
theorem pne_np_iff : PneNPQ ↔ ∃ L ∈ classeNPQ, L ∉ classePQ := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h (Set.Subset.antisymm ATK.ModeloPNP.P_sub_NP hn)
  · rintro ⟨L, hL, hP⟩ heq
    exact hP (heq ▸ hL)

/-! ## YM (forma OS) -/

open ATK.YMOS in
/-- YM na forma OS para um grupo fixo. -/
def YMGrupo (N : ℕ) (G : Subgroup (UN N)) : Prop :=
  CompactoSimples G →
    ∀ μ : Measure G, IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
      ∃ W : Schwinger, LimiteContinuo μ W ∧ OS1 W ∧ OS2 W ∧ OS3 W ∧ NaoGaussiana W ∧
        ∃ Δ : ℝ, 0 < Δ ∧ GapEuclidiano W Δ

theorem ym_iff : ATK.YMOS.YM_OS ↔ ∀ N G, YMGrupo N G := Iff.rfl

/-! ## BSD -/

/-- BSD (posto e fórmula refinada) para uma curva. -/
def BSDCurva (E : WeierstrassCurve ℚ) : Prop :=
  E.IsElliptic → (∃ F : ℂ → ℂ, ATK.LigacaoBSD.Continuacao E F ∧
    analyticOrderAt F 1 = ATK.LigacaoBSD.postoMW E) ∧ ATK.BSDRefinada.FormulaRefinada E

theorem bsd_iff : ATK.BSDRefinada.ClayBSDCompleto ↔ ∀ E, BSDCurva E := by
  constructor
  · rintro ⟨h1, h2⟩ E hE
    exact ⟨h1 E hE, h2 E hE⟩
  · intro h
    exact ⟨fun E hE => (h E hE).1, fun E hE => (h E hE).2⟩

/-! ## Hodge -/

open ATK.HodgeOficial in
/-- Hodge para uma variedade e um grau. -/
def HodgeGrau (C : ConstrucoesHodge) (V : VariedadeProjetivaLisa) (p : ℕ) : Prop :=
  ∀ α : H2p (C.an V) p, ATK.L3Base.IsHodgeClass (C.hodge V p) α →
    ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α

theorem hodge_iff (C : ATK.HodgeOficial.ConstrucoesHodge) :
    ATK.HodgeOficial.HodgeOficial C ↔ ∀ V p, HodgeGrau C V p := Iff.rfl

end ATK.SubelosOutros

#print axioms ATK.SubelosOutros.ns_iff
#print axioms ATK.SubelosOutros.nsDado_zero
#print axioms ATK.SubelosOutros.pne_np_iff
#print axioms ATK.SubelosOutros.ym_iff
#print axioms ATK.SubelosOutros.bsd_iff
#print axioms ATK.SubelosOutros.hodge_iff
