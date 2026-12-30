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
    RankOpenQ M ↔ ∀ E, 2 ≤ M.analyticRank E → residual M E < 1/2 := by
  constructor
  · intro h E hE
    exact (threshold_iff_rank M E).mpr ((rankOpen_iff_eq M).mp h E hE)
  · intro h
    apply (rankOpen_iff_eq M).mpr
    intro E hE
    exact (threshold_iff_rank M E).mp (h E hE)

theorem genuine_R05_iff :
    RankOpenQ ATK.BSDRefinada.modeloCompleto ↔
      ∀ E, 2 ≤ ATK.BSDRefinada.modeloCompleto.analyticRank E →
        residual ATK.BSDRefinada.modeloCompleto E < 1/2 :=
  high_rank_iff_threshold _

/-- Directional obligations; neither is asserted unconditionally. -/
def UpperRank (M : BSDModel) : Prop :=
  ∀ E, 2 ≤ M.analyticRank E → M.rank E ≤ M.analyticRank E

def LowerRank (M : BSDModel) : Prop :=
  ∀ E, 2 ≤ M.analyticRank E → M.analyticRank E ≤ M.rank E

theorem rank_open_iff_directions (M : BSDModel) :
    RankOpenQ M ↔ UpperRank M ∧ LowerRank M := by
  constructor
  · intro h
    have hc := (rankOpen_iff_eq M).mp h
    exact ⟨fun E hE => le_of_eq (hc E hE),
      fun E hE => le_of_eq (hc E hE).symm⟩
  · rintro ⟨hu, hl⟩
    apply (rankOpen_iff_eq M).mpr
    intro E hE
    exact le_antisymm (hu E hE) (hl E hE)

theorem residual_of_directions (M : BSDModel)
    (hu : UpperRank M) (hl : LowerRank M) (E : M.Curve)
    (hE : 2 ≤ M.analyticRank E) : residual M E = 0 := by
  have h : M.rank E = M.analyticRank E := le_antisymm (hu E hE) (hl E hE)
  simp [residual, h]

theorem genuine_R05_directions :
    RankOpenQ ATK.BSDRefinada.modeloCompleto ↔
      UpperRank ATK.BSDRefinada.modeloCompleto ∧
      LowerRank ATK.BSDRefinada.modeloCompleto :=
  rank_open_iff_directions _

end ATK.SD001BSDResidualThreshold

#print axioms ATK.SD001BSDResidualThreshold.threshold_iff_rank
#print axioms ATK.SD001BSDResidualThreshold.high_rank_iff_threshold
#print axioms ATK.SD001BSDResidualThreshold.genuine_R05_iff

#print axioms ATK.SD001BSDResidualThreshold.rank_open_iff_directions
#print axioms ATK.SD001BSDResidualThreshold.residual_of_directions
#print axioms ATK.SD001BSDResidualThreshold.genuine_R05_directions
