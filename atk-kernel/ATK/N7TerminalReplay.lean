import ATK.N7GaussianLocalization
import ATK.N6TerminalReplay
import ATK.TransporteDBN

open Real Complex Filter Topology Set
noncomputable section
namespace ATK.N7TerminalReplay
open ATK.N7FourPoint ATK.N7GaussianLocalization ATK.N7KernelObstruction ATK.DBN

theorem scale_four (c k x y a b : ℝ) :
    (c*Real.exp (k*x)*a)*(c*Real.exp (k*y)*b)^3 =
      (c^4*Real.exp (k*(x+3*y)))*(a*b^3) := by
  rw [mul_pow,mul_pow,← Real.exp_nat_mul]
  have he : k*(x+3*y) = k*x+3*(k*y) := by ring
  rw [he,Real.exp_add]
  ring

theorem sample_four (n : ℕ) (hn : 0 < n) (hs : (-(n:ℝ)^2) ∈ S) (x d : ℝ)
    (hx : 0 ≤ x) (hd : 0 ≤ d) :
    sample n (Real.sqrt x)*sample n (Real.sqrt (x+2*d))^3 ≤
      sample n (Real.sqrt (x+3*d))*sample n (Real.sqrt (x+d))^3 := by
  rw [sample_scaled n hn x hx,sample_scaled n hn (x+2*d) (by positivity),
    sample_scaled n hn (x+3*d) (by positivity),sample_scaled n hn (x+d) (by positivity)]
  rw [scale_four,scale_four]
  have he : x+3*(x+2*d)=x+3*d+3*(x+d) := by ring
  rw [he]
  have h := real_zero_four_point (-(n:ℝ)^2) hs (4*(n:ℝ)^4*x) (4*(n:ℝ)^4*d)
    (by positivity) (by positivity)
  have h1 : 4*(n:ℝ)^4*(x+2*d)=4*(n:ℝ)^4*x+2*(4*(n:ℝ)^4*d) := by ring
  have h2 : 4*(n:ℝ)^4*(x+3*d)=4*(n:ℝ)^4*x+3*(4*(n:ℝ)^4*d) := by ring
  have h3 : 4*(n:ℝ)^4*(x+d)=4*(n:ℝ)^4*x+4*(n:ℝ)^4*d := by ring
  rw [h1,h2,h3]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem not_all_negative : ∃ n : ℕ, (-(n:ℝ)^2) ∉ S := by
  by_contra h
  push_neg at h
  have hf : ∀ᶠ n : ℕ in atTop,
      sample n 10 * sample n (Real.sqrt 300)^3 ≤ sample n 20 * sample n (Real.sqrt 200)^3 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hh := sample_four n hn (h n) 100 100 (by norm_num) (by norm_num)
    norm_num at hh ⊢
    try rw [show Real.sqrt (100:ℝ)=10 by rw [show (100:ℝ)=(10:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)],show Real.sqrt (400:ℝ)=20 by rw [show (400:ℝ)=(20:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hh
    exact hh
  have hl := (sample_limit 10).mul ((sample_limit (Real.sqrt 300)).pow 3)
  have hr := (sample_limit 20).mul ((sample_limit (Real.sqrt 200)).pow 3)
  have hi := le_of_tendsto_of_tendsto hl hr hf
  unfold phiEven at hi
  rw [abs_of_nonneg (by norm_num : 0 ≤ (10:ℝ)),abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (by norm_num : 0 ≤ (20:ℝ)),abs_of_nonneg (Real.sqrt_nonneg _)] at hi
  have hj : (Real.sqrt Real.pi)^4*(ATK.XiPhi.Phi 10*ATK.XiPhi.Phi (Real.sqrt 300)^3) ≤
      (Real.sqrt Real.pi)^4*(ATK.XiPhi.Phi 20*ATK.XiPhi.Phi (Real.sqrt 200)^3) := by
    convert hi using 1 <;> ring
  have hk := le_of_mul_le_mul_left hj (show 0 < (Real.sqrt Real.pi)^4 by
    exact pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
  exact (not_le_of_gt kernel_four_point_violation) hk

theorem N7 : BddBelow S := by
  obtain ⟨n,hn⟩ := not_all_negative
  refine ⟨-(n:ℝ)^2,?_⟩
  intro s hs
  by_contra h
  exact hn (ATK.N5TerminalReplay.N5 s hs _ (le_of_lt (lt_of_not_ge h)))

theorem Lambda_between : ATK.DBN.Lambda ≤ 1/8 :=
  ATK.N6TerminalReplay.Lambda_le_one_eighth N7

theorem RH_iff_Lambda : RiemannHypothesis ↔ ATK.DBN.Lambda ≤ 0 :=
  ATK.DBNF.rh_iff_Lambda_le_zero' ATK.N6TerminalReplay.S_nonempty N7 ATK.N5TerminalReplay.N5


theorem original_forward (h : RiemannHypothesis) : ATK.DBN.Lambda ≤ 0 :=
  ATK.DBN.Lambda_le_zero_of_rh N7 h

theorem refute_unbounded : ¬ ¬ BddBelow S := fun h => h N7

theorem standard_bridge : ATK.ZeroClasses.PontesRH.PonteDeBruijnNewman :=
  ATK.TransporteDBN.ponteDBN_iff.mpr RH_iff_Lambda

theorem original_standard_consumer (hRT : ATK.ZeroClasses.PontesRH.PonteRodgersTao) :
    RiemannHypothesis ↔ ATK.ZeroClasses.PontesRH.ΛdBN = 0 :=
  ATK.ZeroClasses.PontesRH.rh_iff_lambda_zero standard_bridge hRT

end ATK.N7TerminalReplay
#print axioms ATK.N7TerminalReplay.scale_four
#print axioms ATK.N7TerminalReplay.sample_four
#print axioms ATK.N7TerminalReplay.not_all_negative
#print axioms ATK.N7TerminalReplay.N7
#print axioms ATK.N7TerminalReplay.Lambda_between
#print axioms ATK.N7TerminalReplay.RH_iff_Lambda

#print axioms ATK.N7TerminalReplay.original_forward
#print axioms ATK.N7TerminalReplay.refute_unbounded
#print axioms ATK.N7TerminalReplay.standard_bridge
#print axioms ATK.N7TerminalReplay.original_standard_consumer
