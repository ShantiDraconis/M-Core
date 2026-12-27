import ATK.N5Moments
import ATK.HadamardGenero0

open Complex Real Filter Topology
noncomputable section
namespace ATK.N5HadamardData
open ATK.DBN ATK.DBNF ATK.N5Moments ATK.Edrei ATK.Hadamard

theorem negative_zeros (s : ℝ) (hs : s ∈ S) : ZerosNeg (coeff s) := by
  intro w hw
  obtain ⟨z,rfl⟩ := ATK.XiCresc.existe_raiz w
  have hz : H s z = 0 := (ev_coeff s z).symm.trans hw
  have hi : z.im = 0 := hs z hz
  have hn : z.re ≠ 0 := by
    intro h
    have hh : z = 0 := Complex.ext h hi
    exact H_ne_zero_at_zero s (hh ▸ hz)
  constructor
  · simp [pow_two,Complex.mul_im,hi]
  · simp [pow_two,Complex.mul_re,hi]
    exact hn

def A (s : ℝ) : ℝ := 160*Real.exp (s^2)+1

theorem A_pos (s : ℝ) : 0 < A s := by unfold A; positivity

theorem growth (s : ℝ) (w : ℂ) :
    ‖ev (coeff s) w‖ ≤ A s * Real.exp (A s * ‖w‖ ^ (3/4:ℝ)) := by
  obtain ⟨z,rfl⟩ := ATK.XiCresc.existe_raiz w
  rw [ev_coeff]
  have h := ATK.N5ExactThermalAdapter.H_growth s z
  have he : ‖(-z^2 : ℂ)‖ ^ (3/4:ℝ) = ‖z‖*Real.sqrt ‖z‖ := by
    rw [norm_neg,norm_pow,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg z)]
    push_cast
    rw [show (2:ℝ)* (3/4) = 1+1/2 by norm_num,
      Real.rpow_add' (norm_nonneg z) (by norm_num : (1+1/2:ℝ) ≠ 0),
      Real.rpow_one,Real.sqrt_eq_rpow]
  rw [he]
  have hA : 2/3 ≤ A s := by unfold A; linarith [Real.exp_pos (s^2)]
  calc
    _ ≤ 160*Real.exp (s^2+2/3*‖z‖*Real.sqrt ‖z‖) := h
    _ = (160*Real.exp (s^2))*Real.exp (2/3*(‖z‖*Real.sqrt ‖z‖)) := by rw [Real.exp_add]; ring_nf
    _ ≤ A s * Real.exp (A s*(‖z‖*Real.sqrt ‖z‖)) := by
      gcongr
      · unfold A; linarith

theorem alpha_nonneg (s : ℝ) (hs : s ∈ S) (n : ℕ) :
    0 ≤ alphaH (coeff s) n :=
  alphaH_nonneg (coeff_pos s 0) ⟨inteira_coeff s,rfl,negative_zeros s hs⟩ n

theorem alpha_summable (s : ℝ) (hs : s ∈ S) :
    Summable (alphaH (coeff s)) :=
  summable_alpha (coeff_pos s 0) ⟨inteira_coeff s,rfl,negative_zeros s hs⟩
    (A_pos s) (by norm_num : (0:ℝ)<3/4) (by norm_num) (growth s)

theorem coeff_limit (s : ℝ) (hs : s ∈ S) (n : ℕ) :
    Tendsto (fun k => prodCoef (coeff s 0) (alphaH (coeff s)) k n) atTop (𝓝 (coeff s n)) :=
  coef_eq_lim (inteira_coeff s) (coeff_pos s 0) (negative_zeros s hs)
    (A_pos s) (by norm_num : (0:ℝ)<3/4) (by norm_num) (growth s) n

end ATK.N5HadamardData
#print axioms ATK.N5HadamardData.negative_zeros
#print axioms ATK.N5HadamardData.growth
#print axioms ATK.N5HadamardData.alpha_nonneg
#print axioms ATK.N5HadamardData.alpha_summable
#print axioms ATK.N5HadamardData.coeff_limit
