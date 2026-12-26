import ATK.GramSchur
import ATK.GramDois
import ATK.D3Exact.FinalCertificate
namespace ATK.ConcreteSchurGain
open ATK.Conditional.Riemann (DN)
open ATK.GramSchur (uN sN perda_relativa)
theorem gain_1_lower : (331:ℝ)/500 * DN 1 ≤ DN 1 - DN 2 := by
  have h1 := ATK.GramDois.D1_cotas.1
  have h2 := ATK.GramDois.D2_cotas.2
  linarith
theorem gain_2_lower : (169:ℝ)/250 * DN 2 ≤ DN 2 - DN 3 := by
  have h2 := ATK.GramDois.D2_cotas.1
  have h3 := ExactD3.D3_actual_bound
  linarith
theorem gain_1_relative : (331:ℝ)/500 ≤ uN 1 ^ 2 / (sN 1 * DN 1) := by
  rw [← perda_relativa]
  have hp := ATK.RelacionalDN.DN_pos 1
  have hd : DN 2 / DN 1 ≤ 1 - (331:ℝ)/500 := by
    apply (div_le_iff₀ hp).2
    linarith [gain_1_lower]
  linarith

theorem gain_2_relative : (169:ℝ)/250 ≤ uN 2 ^ 2 / (sN 2 * DN 2) := by
  rw [← perda_relativa]
  have hp := ATK.RelacionalDN.DN_pos 2
  have hd : DN 3 / DN 2 ≤ 1 - (169:ℝ)/250 := by
    apply (div_le_iff₀ hp).2
    linarith [gain_2_lower]
  linarith
#print axioms gain_1_lower
#print axioms gain_2_lower
#print axioms gain_1_relative
#print axioms gain_2_relative
end ATK.ConcreteSchurGain
