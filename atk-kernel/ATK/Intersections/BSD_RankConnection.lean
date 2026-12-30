import ATK.Conditional.BSD
namespace ATK.Intersections.BSDRankConnection
open ATK.Conditional.BSD
universe u
theorem rank_iff_branches (M : BSDModel.{u}) :
    BSDRankQ M ↔ GrossZagierKolyvagin M ∧ RankOpenQ M := by
  constructor
  · intro h
    have hc := (bsdRank_iff_eq M).mp h
    exact ⟨fun E _ => (hc E).symm, (rankOpen_iff_eq M).mpr (fun E _ => (hc E).symm)⟩
  · rintro ⟨hB, hO⟩
    exact bsd_rank_conditional hB hO
end ATK.Intersections.BSDRankConnection
#print axioms ATK.Intersections.BSDRankConnection.rank_iff_branches
