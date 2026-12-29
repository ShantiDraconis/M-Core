import ATK.Round17.RvMAllHeights
import ATK.BLProva
open Filter Topology
namespace ATK.Round17
open ATK.BohrLandau
open ATK.FechamentoO1 (N)

/-- Unconditional bound: distinct exterior zeros divided by the total
multiplicity-weighted count tend to zero. This does not establish the
distinct/ distinct density in the original Bohr–Landau consumer. -/
theorem exterior_distinct_over_weighted (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun T : ℝ =>
      (((direita (1/2 + δ) T).ncard : ℝ) +
         (esquerda (1/2 - δ) T).ncard) / (N T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := ATK.BLProva.fora_da_faixa δ hδ
  have hlim : Tendsto (fun T : ℝ => |C| / ((N T : ℝ) / T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop weighted_count_growth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with T
    positivity
  · filter_upwards [eventually_ge_atTop (2 : ℝ), weighted_count_growth.eventually_ge_atTop (1 : ℝ)] with T hT hN
    have hT0 : 0 < T := by linarith
    have hN0 : 0 < (N T : ℝ) := by
      linarith [(one_le_div hT0).mp hN]
    have hu := (hC T hT).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hT0.le)
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right hu hN0.le

end ATK.Round17
#print axioms ATK.Round17.exterior_distinct_over_weighted
