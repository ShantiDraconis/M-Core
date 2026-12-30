import ATK.Conditional.BSD
namespace ATK.Intersections.BSDRankConnection
open ATK.Conditional.BSD
universe u
theorem rank_iff_branches (M : BSDModel.{u}) :
    BSDRank M ↔ GrossZagierKolyvagin M ∧ RankOpen M := by
  constructor
  · intro h
    exact ⟨fun E _ => (h E).symm, fun E _ => (h E).symm⟩
  · rintro ⟨hB, hO⟩
    exact bsd_rank_conditional hB hO
end ATK.Intersections.BSDRankConnection
#print axioms ATK.Intersections.BSDRankConnection.rank_iff_branches
