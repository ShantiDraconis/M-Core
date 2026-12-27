import ATK.N5TerminalReplay

open Complex Real Polynomial Filter Topology Finset
noncomputable section
namespace ATK.N7FourPoint
open ATK.DBN ATK.N5Moments ATK.N5HadamardData ATK.N5RealApproximants ATK.Hadamard

theorem linear_factor_four_point (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*(a+2*b)^3 ≤ (a+3*b)*(a+b)^3 := by
  have he : (a+3*b)*(a+b)^3-a*(a+2*b)^3 = 2*a*b^3+3*b^4 := by ring
  have hnon : 0 ≤ 2*a*b^3+3*b^4 := by positivity
  linarith

theorem affine_four_point (α x d : ℝ) (hα : 0 ≤ α) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    (1+α*x)*(1+α*(x+2*d))^3 ≤ (1+α*(x+3*d))*(1+α*(x+d))^3 := by
  have h := linear_factor_four_point (1+α*x) (α*d) (by positivity) (by positivity)
  convert h using 1 <;> ring

def Q (s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  N5Moments.coeff s 0 * ∏ j ∈ range n, (1 + alphaH (N5Moments.coeff s) j * x)

theorem Q_four_point (s : ℝ) (hs : s ∈ S) (n : ℕ) (x d : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    Q s n x * Q s n (x+2*d)^3 ≤ Q s n (x+3*d) * Q s n (x+d)^3 := by
  unfold Q
  let a := N5Moments.coeff s 0
  have ha : 0 ≤ a := (coeff_pos s 0).le
  let α := alphaH (N5Moments.coeff s)
  have hh : (∏ j ∈ range n, (1+α j*x)*(1+α j*(x+2*d))^3) ≤
      ∏ j ∈ range n, (1+α j*(x+3*d))*(1+α j*(x+d))^3 := by
    apply Finset.prod_le_prod₀
    · intro j hj
      have hα := alpha_nonneg s hs j
      change 0 ≤ (1+α j*x)*(1+α j*(x+2*d))^3
      have hα' : 0 ≤ α j := hα
      positivity
    · intro j hj
      exact affine_four_point _ _ _ (alpha_nonneg s hs j) hx hd
  simp only [Finset.prod_mul_distrib,Finset.prod_pow] at hh
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ a^4 by positivity)
  change a * (∏ j ∈ range n, (1+α j*x)) * (a * ∏ j ∈ range n, (1+α j*(x+2*d)))^3 ≤
    a * (∏ j ∈ range n, (1+α j*(x+3*d))) * (a * ∏ j ∈ range n, (1+α j*(x+d)))^3
  convert h using 1 <;> ring

theorem Q_eval (s : ℝ) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ((p s n).map (algebraMap ℝ ℂ)).eval (I*(Real.sqrt x:ℂ)) = (Q s n x : ℂ) := by
  have hz : (I*(Real.sqrt x:ℂ))^2 = -(x:ℂ) := by
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt hx]
    ring
  simp only [p,Q,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_X,Polynomial.map_pow,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_pow,hz]
  push_cast
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  change 1-(alphaH (N5Moments.coeff s) j:ℂ)*(-(x:ℂ)) = _
  ring

def L (s x : ℝ) : ℝ := (H s (I*(Real.sqrt x:ℂ))).re

theorem Q_limit (s : ℝ) (hs : s ∈ S) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => Q s n x) atTop (𝓝 (L s x)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (p_pointwise s hs (I*(Real.sqrt x:ℂ)))
  simpa only [Function.comp_def,Q_eval s _ x hx,Complex.ofReal_re,L] using h

theorem real_zero_four_point (s : ℝ) (hs : s ∈ S) (x d : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    L s x * L s (x+2*d)^3 ≤ L s (x+3*d) * L s (x+d)^3 := by
  have hl := (Q_limit s hs x hx).mul ((Q_limit s hs (x+2*d) (by positivity)).pow 3)
  have hr := (Q_limit s hs (x+3*d) (by positivity)).mul ((Q_limit s hs (x+d) (by positivity)).pow 3)
  exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n => Q_four_point s hs n x d hx hd)

end ATK.N7FourPoint
#print axioms ATK.N7FourPoint.linear_factor_four_point
#print axioms ATK.N7FourPoint.affine_four_point
#print axioms ATK.N7FourPoint.Q_four_point
#print axioms ATK.N7FourPoint.Q_eval
#print axioms ATK.N7FourPoint.Q_limit
#print axioms ATK.N7FourPoint.real_zero_four_point
