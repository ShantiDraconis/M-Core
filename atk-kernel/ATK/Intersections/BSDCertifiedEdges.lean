import ATK.Intersections.BSD_RankConnection
import ATK.BSDContinuationBound
import ATK.MordellWeilGeral

/-! These are proofs of edges, not proofs of the open vertices. The two finite
countermodels only test the abstract interface, not elliptic curves. -/
namespace ATK.Intersections.BSDCertifiedEdges

open ATK.Conditional.BSD ATK.BSDRefinada

noncomputable abbrev actual := ATK.BSDRefinada.modeloCompleto

theorem modularity_edge (h7 : RefinedOpen actual) :
    ATK.LigacaoBSD.Modularidade :=
  ATK.BSDContinuationBound.modularidade_of_refined h7

theorem rank_iff_with_continuation
    (h : ATK.LigacaoBSD.Modularidade) :
    ATK.LigacaoBSD.ClayBSD ↔ GrossZagierKolyvagin actual ∧ RankOpenQ actual :=
  ((ATK.LigacaoBSD.posto_iff h ATK.MordellWeilGeral.mordellWeil _).symm).trans
    (ATK.Intersections.BSDRankConnection.rank_iff_branches actual)

theorem full_iff_branches :
    ClayBSDCompleto ↔ GrossZagierKolyvagin actual ∧ RankOpenQ actual ∧ RefinedOpen actual := by
  constructor
  · rintro ⟨hr, hf⟩
    have h7 : RefinedOpen actual := ATK.BSDRefinada.refinedOpen_iff.mpr hf
    obtain ⟨hB, h6⟩ := (rank_iff_with_continuation (modularity_edge h7)).mp hr
    exact ⟨hB, h6, h7⟩
  · rintro ⟨hB, h6, h7⟩
    exact ATK.BSDContinuationBound.full_of_remaining ATK.MordellWeilGeral.mordellWeil hB h6 h7

theorem rank_obstruction {M : BSDModel} :
    (¬ BSDRankQ M) ↔
      (∃ E, M.analyticRank E ≤ 1 ∧ M.rank E ≠ M.analyticRank E) ∨
      (∃ E, 2 ≤ M.analyticRank E ∧ M.rank E ≠ M.analyticRank E) := by
  rw [bsdRank_iff_eq]
  classical
  constructor
  · intro hn
    have he : ∃ E, M.analyticRank E ≠ M.rank E := not_forall.mp hn
    obtain ⟨E, hE⟩ := he
    by_cases hl : M.analyticRank E ≤ 1
    · exact Or.inl ⟨E, hl, Ne.symm hE⟩
    · exact Or.inr ⟨E, by omega, Ne.symm hE⟩
  · intro h hr
    rcases h with ⟨E, _, hE⟩ | ⟨E, _, hE⟩
    · exact hE (hr E).symm
    · exact hE (hr E).symm

private def splitModel (r0 r2 : ℕ) : BSDModel where
  Curve := Bool
  rank t := if t then r2 else r0
  analyticRank t := if t then 2 else 0
  RefinedFormula _ := True

theorem low_not_high : ∃ M : BSDModel.{0}, GrossZagierKolyvagin M ∧ ¬ RankOpenQ M := by
  refine ⟨splitModel 0 1, ?_, ?_⟩
  · intro t ht
    cases t <;> simp_all [splitModel]
  · intro h
    have hf := (rankOpen_iff_eq _).mp h true (by decide)
    simp [splitModel] at hf

theorem high_not_low : ∃ M : BSDModel.{0}, RankOpenQ M ∧ ¬ GrossZagierKolyvagin M := by
  refine ⟨splitModel 1 2, ?_, ?_⟩
  · apply (rankOpen_iff_eq _).mpr
    intro t ht
    cases t <;> simp_all [splitModel]
  · intro h
    have hf := h false (by decide)
    simp [splitModel] at hf

end ATK.Intersections.BSDCertifiedEdges

#print axioms ATK.Intersections.BSDCertifiedEdges.modularity_edge
#print axioms ATK.Intersections.BSDCertifiedEdges.rank_iff_with_continuation
#print axioms ATK.Intersections.BSDCertifiedEdges.full_iff_branches
#print axioms ATK.Intersections.BSDCertifiedEdges.rank_obstruction
#print axioms ATK.Intersections.BSDCertifiedEdges.low_not_high
#print axioms ATK.Intersections.BSDCertifiedEdges.high_not_low
