import ATK.Intersections.BSD_RankConnection
import ATK.BSDContinuationBound
import ATK.MordellWeilGeral

namespace ATK.BSDRankUnconditionalBridge
open ATK.Conditional.BSD ATK.LigacaoBSD ATK.BSDRefinada

/-- A rank equality in the genuine model cannot hold in its
missing-continuation branch (analytic rank was defined as rank + 1). -/
theorem continuation_of_rank (hRank : BSDRankQ modeloCompleto)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) : ∃ F, Continuacao E F := by
  classical
  by_contra hex
  have h := (bsdRank_iff_eq modeloCompleto).mp hRank ⟨E, hE⟩
  change postoAnalitico ⟨E, hE⟩ = (postoMW E).toNat at h
  unfold postoAnalitico at h
  rw [dif_neg hex] at h
  change (postoMW E).toNat + 1 = (postoMW E).toNat at h
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) h.symm

theorem modularidade_of_rank (hRank : BSDRankQ modeloCompleto) : Modularidade :=
  ATK.BSDContinuationBound.modularidade_iff_continuation.mpr (continuation_of_rank hRank)

/-- The genuine Lean rank statement and the classical rank statement are
equivalent without requiring a separate global Modularity input. -/
theorem rank_iff_clay : BSDRankQ modeloCompleto ↔ ClayBSD := by
  constructor
  · intro h
    exact (posto_iff (modularidade_of_rank h) ATK.MordellWeilGeral.mordellWeil
      (fun E => FormulaRefinada E.1)).mp h
  · intro h
    have hm : Modularidade := ATK.BSDContinuationBound.modularidade_iff_continuation.mpr
      (fun E hE => by obtain ⟨F, hF, _⟩ := h E hE; exact ⟨F, hF⟩)
    exact (posto_iff hm ATK.MordellWeilGeral.mordellWeil (fun E => FormulaRefinada E.1)).mpr h

/-- W06 + W07 have the exact classical rank target without borrowing
the refined formula from W08. This is an equivalence, not a proof of rank. -/
theorem clay_rank_iff_w06_w07 :
    ClayBSD ↔ GrossZagierKolyvagin modeloCompleto ∧ RankOpenQ modeloCompleto :=
  rank_iff_clay.symm.trans
    (ATK.Intersections.BSDRankConnection.rank_iff_branches modeloCompleto)

theorem full_iff_clay_full : BSDFull modeloCompleto ↔ ClayBSDCompleto := by
  change (BSDRankQ modeloCompleto ∧ RefinedOpen modeloCompleto) ↔
    (ClayBSD ∧ ∀ E : WeierstrassCurve ℚ, E.IsElliptic → FormulaRefinada E)
  exact and_congr rank_iff_clay ATK.BSDRefinada.refinedOpen_iff

#print axioms ATK.BSDRankUnconditionalBridge.continuation_of_rank
#print axioms ATK.BSDRankUnconditionalBridge.modularidade_of_rank
#print axioms ATK.BSDRankUnconditionalBridge.rank_iff_clay
#print axioms ATK.BSDRankUnconditionalBridge.clay_rank_iff_w06_w07
#print axioms ATK.BSDRankUnconditionalBridge.full_iff_clay_full
end ATK.BSDRankUnconditionalBridge
