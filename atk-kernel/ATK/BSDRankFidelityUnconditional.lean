import ATK.BSDSharpConvergence
import ATK.BSDRefinada
import ATK.IntegracaoFCBSDMW
import ATK.PonteModularCurva32

namespace ATK.BSDRankFidelityUnconditional

open ATK.LigacaoBSD ATK.Conditional.BSD
open ATK.BSDRefinada ATK.FC.HasseWeil ATK.FC.BSD

/-- The actual fallback rank+1 makes rank agreement force existence of a continuation.
The finite-order clause follows from the independently proved Dirichlet bound. -/
theorem modularidade_of_rank (refinada : CurvaQ → Prop)
    (h : BSDRankQ (modeloPosto refinada)) : Modularidade := by
  intro E hE
  have hE' := (bsdRank_iff_eq _).mp h ⟨E, hE⟩
  have hex : ∃ F : ℂ → ℂ, Continuacao E F := by
    by_contra hn
    simp only [modeloPosto, postoAnalitico, dif_neg hn] at hE'
    omega
  obtain ⟨F, hF⟩ := hex
  exact ⟨F, hF, ATK.BSDSharpConvergence.ordem_ne_top_all hF⟩

theorem modularidade_of_clay (h : ClayBSD) : Modularidade := by
  intro E hE
  obtain ⟨F, hF, _⟩ := h E hE
  exact ⟨F, hF, ATK.BSDSharpConvergence.ordem_ne_top_all hF⟩

/-- Exact original rank equivalence, with both former premises supplied internally. -/
theorem posto_iff_unconditional (refinada : CurvaQ → Prop) :
    BSDRankQ (modeloPosto refinada) ↔ ClayBSD := by
  constructor
  · intro h
    exact (posto_iff (modularidade_of_rank refinada h)
      ATK.MordellWeilGeral.mordellWeil refinada).mp h
  · intro h
    exact (posto_iff (modularidade_of_clay h)
      ATK.MordellWeilGeral.mordellWeil refinada).mpr h

/-- Exact original refined gate consumer (ledger row 939) with no modularity premise. -/
theorem bsdFull_iff_unconditional :
    BSDFull modeloCompleto ↔ ClayBSDCompleto := by
  constructor
  · intro h
    exact (bsdFull_iff (modularidade_of_rank _ h.1)
      ATK.MordellWeilGeral.mordellWeil).mp h
  · intro h
    exact (bsdFull_iff (modularidade_of_clay h.1)
      ATK.MordellWeilGeral.mordellWeil).mpr h

theorem modularidade_of_hasseWeilQ (hHW : HasseWeilQ) : Modularidade := by
  intro E hE
  letI : E.IsElliptic := hE
  obtain ⟨L, hL⟩ := hHW E
  have hF := ATK.IntegracaoFCBSD.continuacao_de_analitica hL
  exact ⟨L, hF, ATK.BSDSharpConvergence.ordem_ne_top_all hF⟩

/-- Exact original modularity and MW premises are redundant in row 651,
while the independent Hasse--Weil premise remains necessary for this route. -/
theorem bsdRank_iff_weak_of_hasseWeilQ (hHW : HasseWeilQ) (refinada : CurvaQ → Prop) :
    BSDRankQ (modeloPosto refinada) ↔ Weak ℚ :=
  (posto_iff_unconditional refinada).trans (ATK.IntegracaoFCBSDMW.clayBSD_iff_weak hHW)

/-- Complete precise relation with the FC condition, without assuming Hasse--Weil. -/
theorem bsdRank_iff_weak_and_hasseWeilQ (refinada : CurvaQ → Prop) :
    BSDRankQ (modeloPosto refinada) ↔ Weak ℚ ∧ HasseWeilQ := by
  constructor
  · intro h
    have hw := ATK.IntegracaoFCBSDMW.hasseWeilQ_de_modularidade (modularidade_of_rank refinada h)
    exact ⟨(bsdRank_iff_weak_of_hasseWeilQ hw refinada).mp h, hw⟩
  · rintro ⟨h,hw⟩
    exact (bsdRank_iff_weak_of_hasseWeilQ hw refinada).mpr h

/-- The exact refined data already contains analytic continuation, without any rank premise. -/
theorem hasseWeilQ_of_refined
    (h : ∀ E : WeierstrassCurve ℚ, E.IsElliptic → FormulaRefinada E) : HasseWeilQ := by
  intro E hE
  obtain ⟨_, Lc, _⟩ := h E hE
  exact ⟨Lc.L, fun z => Lc.entire.analyticAt z, Lc.euler_eq⟩

/-- Cross-library full-model fidelity requires no independent Hasse--Weil premise,
since this is already part of the genuine refined formula. -/
theorem bsdFull_iff_weak_and_refined :
    BSDFull modeloCompleto ↔ Weak ℚ ∧
      (∀ E : WeierstrassCurve ℚ, E.IsElliptic → FormulaRefinada E) := by
  constructor
  · intro h
    have hc := bsdFull_iff_unconditional.mp h
    exact ⟨ATK.IntegracaoFCBSD.clayBSD_weak hc.1, hc.2⟩
  · rintro ⟨hw, hf⟩
    exact bsdFull_iff_unconditional.mpr
      ⟨ATK.IntegracaoFCBSDMW.weak_clayBSD (hasseWeilQ_of_refined hf) hw, hf⟩

open ATK.L4Base ATK.PonteModularCurva32

local instance : E32.IsElliptic := E32_eliptica
local instance : AddGroup.FG E32.toAffine.Point := ATK.MordellWeilGeral.mordellWeil_fg E32

/-- The FC Hasse--Weil existence clause is inhabited for this actual curve. -/
theorem hasseWeil_E32 : ∃ L, HasAnalyticContinuation E32 L :=
  ⟨Lcurva32, fun z => existe_continuacao.1.analyticAt z, existe_continuacao.2⟩

/-- The actual FC order/rank equality (same type as Weak's pointwise conclusion)
for every meromorphic continuation of E32, with no assumed BSD. -/
theorem weakBSD_E32 (L : ℂ → ℂ) (hL : HasMeromorphicContinuation E32 L) :
    meromorphicOrderAt L 1 = AddCommGroup.freeRank E32.toAffine.Point := by
  have hF := existe_continuacao
  have hord := (bsd_posto_curva32_incondicional hF).2
  rw [meromorphicOrderAt_congr (hL.unique (ATK.IntegracaoFCBSD.continuacao_meromorfa hF) 1),
    (hF.1.analyticAt 1).meromorphicOrderAt_eq, hord, ATK.IntegracaoFCBSD.postoMW_eq_freeRank]
  simp

end ATK.BSDRankFidelityUnconditional

#print axioms ATK.BSDRankFidelityUnconditional.modularidade_of_rank
#print axioms ATK.BSDRankFidelityUnconditional.modularidade_of_clay
#print axioms ATK.BSDRankFidelityUnconditional.posto_iff_unconditional
#print axioms ATK.BSDRankFidelityUnconditional.bsdFull_iff_unconditional
#print axioms ATK.BSDRankFidelityUnconditional.modularidade_of_hasseWeilQ
#print axioms ATK.BSDRankFidelityUnconditional.bsdRank_iff_weak_of_hasseWeilQ
#print axioms ATK.BSDRankFidelityUnconditional.bsdRank_iff_weak_and_hasseWeilQ
#print axioms ATK.BSDRankFidelityUnconditional.hasseWeil_E32
#print axioms ATK.BSDRankFidelityUnconditional.weakBSD_E32

#print axioms ATK.BSDRankFidelityUnconditional.hasseWeilQ_of_refined
#print axioms ATK.BSDRankFidelityUnconditional.bsdFull_iff_weak_and_refined
