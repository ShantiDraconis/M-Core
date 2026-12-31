import ATK.Round17.WeightedBohrLandau

set_option maxHeartbeats 200000
namespace Dag_right_density_ffbd5ad0c06fb7b444c2f037_0
theorem witness : (∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun T : ℝ => ATK.Round17.weightedRight (1/2 + δ) T / (ATK.FechamentoO1.N T : ℝ)) Filter.atTop (nhds 0)) := ATK.Round17.weighted_right_density
end Dag_right_density_ffbd5ad0c06fb7b444c2f037_0
