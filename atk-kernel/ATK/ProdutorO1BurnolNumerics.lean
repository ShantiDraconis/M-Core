import ATK.ProdutorO1

open Real Set Filter Topology
namespace ATK.ProdutorO1Burnol
open ATK.Conditional.Riemann (DN DN_nonneg)
open ATK.ProdutorO1 (Q log_pos_N log_two_lt CertD256)

/-- `C₀ = 2 + γ − log 4π = Σ_ρ 1/(ρ(1 − ρ))`. -/
noncomputable def C0 : ℝ := 2 + eulerMascheroniConstant - Real.log (4 * π)

theorem C0_gt : (4619 / 10 ^ 5 : ℝ) < C0 := ATK.GamaCotas.C0_cotas.1

/-- `log 258 ≤ 8 log 2 + 1/128`. -/
theorem log_258_le : Real.log 258 ≤ 8 * Real.log 2 + 1 / 128 := by
  have hm := Real.log_mul (x := 256) (y := 258 / 256) (by norm_num) (by norm_num)
  have e : (256 : ℝ) * (258 / 256) = 258 := by norm_num
  rw [e] at hm
  have hp : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have hq : Real.log (258 / 256) ≤ 258 / 256 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

/-- **`Q₂₅₆ < C₀`** sob o certificado de `D₂₅₆`: `Q₂₅₆ ≤ 0,00823372·(8 log 2 + 1/128) < 0,04619`. -/
theorem Q_256_lt_C0 (h256 : CertD256) : Q 256 < C0 := by
  have e : Q 256 = DN 256 * Real.log 258 := by
    unfold Q
    congr 1
    norm_num
  rw [e]
  have hl0 : 0 ≤ Real.log 258 := Real.log_nonneg (by norm_num)
  have h1 : DN 256 * Real.log 258 ≤ 823372 / 10 ^ 8 * Real.log 258 :=
    mul_le_mul_of_nonneg_right h256 hl0
  have h2 := log_258_le
  have h3 := log_two_lt
  have h4 := C0_gt
  linarith

end ATK.ProdutorO1Burnol
#print axioms ATK.ProdutorO1Burnol.Q_256_lt_C0
