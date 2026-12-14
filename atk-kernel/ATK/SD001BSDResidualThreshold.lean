import ATK.SD001DiscreteGap
import ATK.Conditional.BSD
import ATK.BSDRefinada

namespace ATK.SD001BSDResidualThreshold
open ATK.Conditional.BSD

noncomputable def residual (M : BSDModel) (E : M.Curve) : ℝ :=
  ((M.rank E : ℝ) - (M.analyticRank E : ℝ))^2 /
    (1 + ((M.rank E : ℝ) - (M.analyticRank E : ℝ))^2)

theorem threshold_iff_rank (M : BSDModel) (E : M.Curve) :
    residual M E < 1/2 ↔ M.rank E = M.analyticRank E := by
  exact SD001DiscreteGap.rank_threshold (M.rank E) (M.analyticRank E)

theorem high_rank_iff_threshold (M : BSDModel) :
    RankOpen M ↔ ∀ E, 2 ≤ M.analyticRank E → residual M E < 1/2 := by
  constructor
  · intro h E hE
    exact (threshold_iff_rank M E).mpr (h E hE)
  · intro h E hE
    exact (threshold_iff_rank M E).mp (h E hE)

theorem genuine_R05_iff :
    RankOpen ATK.BSDRefinada.modeloCompleto ↔
      ∀ E, 2 ≤ ATK.BSDRefinada.modeloCompleto.analyticRank E →
        residual ATK.BSDRefinada.modeloCompleto E < 1/2 :=
  high_rank_iff_threshold _

end ATK.SD001BSDResidualThreshold

#print axioms ATK.SD001BSDResidualThreshold.threshold_iff_rank
#print axioms ATK.SD001BSDResidualThreshold.high_rank_iff_threshold
#print axioms ATK.SD001BSDResidualThreshold.genuine_R05_iff
