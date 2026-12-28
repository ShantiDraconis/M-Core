import ATK.N5HadamardData
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

open Complex Real Polynomial Filter Topology Metric Set
noncomputable section
namespace ATK.N5RealApproximants
open ATK.DBN ATK.Edrei ATK.Hadamard ATK.N5Moments ATK.N5HadamardData

def q (s : ℝ) (n : ℕ) : ℝ[X] :=
  C (N5Moments.coeff s 0) * ∏ j ∈ Finset.range n, (1 + C (alphaH (N5Moments.coeff s) j)*X)

theorem coeff_q (s : ℝ) (N n : ℕ) :
    (q s N).coeff n = prodCoef (N5Moments.coeff s 0) (alphaH (N5Moments.coeff s)) N n := by
  induction N generalizing n with
  | zero => simp [q,prodCoef,coeff_C]
  | succ N ih =>
    have he : q s (N+1) = q s N*(1+C (alphaH (N5Moments.coeff s) N)*X) := by
      simp only [q,Finset.prod_range_succ]
      ring
    rw [he,mul_add,mul_one,coeff_add]
    rw [show q s N * (C (alphaH (N5Moments.coeff s) N)*X) =
      C (alphaH (N5Moments.coeff s) N)*(q s N*X) by ring,coeff_C_mul]
    cases n with
    | zero => simp [prodCoef,ih,coeff_mul_X_zero]
    | succ n => simp [prodCoef,ih,coeff_mul_X]

theorem prodCoef_le_coeff (s : ℝ) (hs : s ∈ S) (N n : ℕ) :
    prodCoef (N5Moments.coeff s 0) (alphaH (N5Moments.coeff s)) N n ≤ N5Moments.coeff s n := by
  apply ge_of_tendsto (coeff_limit s hs n)
  filter_upwards [eventually_ge_atTop N] with k hk
  exact prodCoef_mono (coeff_pos s 0).le (alpha_nonneg s hs) n hk

theorem eval_tsum (p : ℂ[X]) (z : ℂ) :
    p.eval z = ∑' n : ℕ, p.coeff n*z^n := by
  rw [tsum_eq_sum (s := p.support)]
  · rw [eval_eq_sum,Polynomial.sum]
  · intro n hn
    rw [notMem_support_iff.mp hn,zero_mul]

theorem q_pointwise (s : ℝ) (hs : s ∈ S) (w : ℂ) :
    Tendsto (fun N => ((q s N).map (algebraMap ℝ ℂ)).eval w) atTop (𝓝 (ev (N5Moments.coeff s) w)) := by
  have h := tendsto_tsum_of_dominated_convergence
    (inteira_coeff s ‖w‖ (norm_nonneg w))
    (f := fun N n => (prodCoef (N5Moments.coeff s 0) (alphaH (N5Moments.coeff s)) N n : ℂ)*w^n)
    (g := fun n => (N5Moments.coeff s n : ℂ)*w^n)
    (fun n => ((Complex.continuous_ofReal.tendsto _).comp (coeff_limit s hs n)).mul_const (w^n))
    (Eventually.of_forall fun N n => by
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (prodCoef_nonneg (coeff_pos s 0).le (alpha_nonneg s hs) N n),
        abs_of_pos (coeff_pos s n)]
      exact mul_le_mul_of_nonneg_right (prodCoef_le_coeff s hs N n) (pow_nonneg (norm_nonneg _) _))
  apply h.congr
  intro N
  rw [eval_tsum]
  simp only [coeff_map,coeff_q]
  rfl

def p (s : ℝ) (n : ℕ) : ℝ[X] :=
  C (N5Moments.coeff s 0) * ∏ j ∈ Finset.range n, (1-C (alphaH (N5Moments.coeff s) j)*X^2)

theorem eval_p (s : ℝ) (n : ℕ) (z : ℂ) :
    ((p s n).map (algebraMap ℝ ℂ)).eval z =
      ((q s n).map (algebraMap ℝ ℂ)).eval (-z^2) := by
  simp only [p,q,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.map_sub,
    Polynomial.map_add,Polynomial.map_one,Polynomial.map_X,Polynomial.map_pow,
    Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  ring

theorem p_nonzero (s : ℝ) (n : ℕ) : p s n ≠ 0 := by
  intro h
  have hh := congrArg (fun p : ℝ[X] => p.eval 0) h
  simp [p,Polynomial.eval_prod] at hh
  exact (coeff_pos s 0).ne' hh

theorem p_roots (s : ℝ) (hs : s ∈ S) (n : ℕ) (z : ℂ)
    (hz : z ∈ ((p s n).map (algebraMap ℝ ℂ)).roots) : z.im^2 ≤ 0 := by
  have h := (Polynomial.mem_roots (Polynomial.map_ne_zero (p_nonzero s n))).mp hz
  change ((p s n).map (algebraMap ℝ ℂ)).eval z = 0 at h
  simp only [p,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_X,Polynomial.map_pow,
    Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_pow] at h
  have h0 : (algebraMap ℝ ℂ) (N5Moments.coeff s 0) ≠ 0  := by
    change ((N5Moments.coeff s 0 : ℝ):ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (coeff_pos s 0).ne'
  obtain ⟨j,hj,hjz⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left h0)
  have ha := alpha_nonneg s hs j
  have he : (algebraMap ℝ ℂ) (alphaH (N5Moments.coeff s) j) * z^2 = 1 := by linear_combination -hjz
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hr hi
  have hp : 0 < alphaH (N5Moments.coeff s) j := by
    by_contra hneg
    have hzero : alphaH (N5Moments.coeff s) j=0 := le_antisymm (le_of_not_gt hneg) ha
    simp [hzero] at hr
  by_contra hn
  have hz0 : z.im ≠ 0 := by intro hz0; simp [hz0] at hn
  have hzre : z.re=0 := by
    have hi0 := hi.resolve_left hp.ne'
    have hm : z.re*z.im = 0 := by nlinarith
    exact (mul_eq_zero.mp hm).resolve_right hz0
  rw [hzre] at hr
  nlinarith [mul_nonneg hp.le (sq_nonneg z.im)]

theorem p_pointwise (s : ℝ) (hs : s ∈ S) (z : ℂ) :
    Tendsto (fun n => ((p s n).map (algebraMap ℝ ℂ)).eval z) atTop (𝓝 (H s z)) := by
  rw [← ev_coeff s z]
  simpa only [eval_p] using q_pointwise s hs (-z^2)


theorem p_uniform (s : ℝ) (hs : s ∈ S) (z0 : ℂ) (r : ℝ) :
    TendstoUniformlyOn (fun n z => ((p s n).map (algebraMap ℝ ℂ)).eval z)
      (H s) atTop (closedBall z0 r) := by
  let R := ‖z0‖+max r 0
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hnorm : ∀ z ∈ closedBall z0 r, ‖z‖ ≤ R := by
    intro z hz
    have hdist : ‖z-z0‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hz
    calc ‖z‖ = ‖(z-z0)+z0‖ := by ring_nf
      _ ≤ ‖z-z0‖+‖z0‖ := norm_add_le _ _
      _ ≤ R := by dsimp [R]; linarith [le_max_left r 0]
  let F : ℕ → ℂ → ℂ := fun n z => -(alphaH (N5Moments.coeff s) n:ℂ)*z^2
  have hu : Summable (fun n => R^2*alphaH (N5Moments.coeff s) n) :=
    (alpha_summable s hs).mul_left _
  have hb : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall z0 r, ‖F n z‖ ≤ R^2*alphaH (N5Moments.coeff s) n := by
    apply Eventually.of_forall
    intro n z hz
    unfold F
    rw [norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (alpha_nonneg s hs n),mul_comm (R^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz) 2) (alpha_nonneg s hs n)
  have hc : ∀ n, ContinuousOn (F n) (closedBall z0 r) := by intro n; unfold F; fun_prop
  have h := (hu.hasProdUniformlyOn_nat_one_add (isCompact_closedBall z0 r) hb hc).tendstoUniformlyOn_finsetRange
  let c : ℂ := N5Moments.coeff s 0
  let P : ℂ → ℂ := fun z => ∏' n, (1+F n z)
  have he : ∀ n z, ((p s n).map (algebraMap ℝ ℂ)).eval z =
      c * ∏ j ∈ Finset.range n, (1+F j z) := by
    intro n z
    simp only [p,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.map_sub,
      Polynomial.map_one,Polynomial.map_X,Polynomial.map_pow,
      Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_pow]
    unfold c
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    unfold F
    change 1-(alphaH (N5Moments.coeff s) j:ℂ)*z^2 = _
    ring
  have hconv : TendstoUniformlyOn (fun n z => ((p s n).map (algebraMap ℝ ℂ)).eval z)
      (fun z => c*P z) atTop (closedBall z0 r) := by
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    have hc0 : 0 < ‖c‖ := by
      apply norm_pos_iff.mpr
      exact Complex.ofReal_ne_zero.mpr (coeff_pos s 0).ne'
    intro ε hε
    filter_upwards [h (ε/‖c‖) (div_pos hε hc0)] with n hn z hz
    rw [he,dist_eq_norm,← mul_sub,norm_mul]
    have hh := hn z hz
    rw [dist_eq_norm] at hh
    exact (mul_lt_mul_of_pos_left hh hc0).trans_le (le_of_eq (by field_simp))
  apply hconv.congr_right
  intro z hz
  exact tendsto_nhds_unique (hconv.tendsto_at hz) (p_pointwise s hs z)

end ATK.N5RealApproximants
#print axioms ATK.N5RealApproximants.coeff_q
#print axioms ATK.N5RealApproximants.q_pointwise
#print axioms ATK.N5RealApproximants.p_nonzero
#print axioms ATK.N5RealApproximants.p_roots
#print axioms ATK.N5RealApproximants.p_pointwise

#print axioms ATK.N5RealApproximants.p_uniform
