import Dag_right_density_ffbd5ad0c06fb7b444c2f037_0
import Dag_reflection_bea50165ea67ff4ae6803258_0

set_option maxHeartbeats 200000
namespace Dag_bilateral_4755d362c2b40ca273d8291a_0
theorem witness : (∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun T : ℝ => (ATK.Round17.weightedRight (1/2 + δ) T + ATK.Round17.weightedLeft (1/2 - δ) T) / (ATK.FechamentoO1.N T : ℝ)) Filter.atTop (nhds 0)) := by
  intro δ hδ
  have h := Dag_right_density_ffbd5ad0c06fb7b444c2f037_0.witness δ hδ
  convert h.add h using 1
  · ext T
    rw [← Dag_reflection_bea50165ea67ff4ae6803258_0.witness δ T, add_div]
  · simp
end Dag_bilateral_4755d362c2b40ca273d8291a_0
