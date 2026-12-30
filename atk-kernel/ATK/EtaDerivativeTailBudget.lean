import ATK.EtaFiniteDifferentialGram
import Mathlib.Analysis.Complex.CauchyIntegral

namespace ATK.BLEulerMaclaurin
open Complex

/-- Cauchy derivative estimate from an actual closed disk and its boundary,
with the radius retained as an independent positive parameter. -/
theorem cauchy_derivative_budget {f : ℂ → ℂ} {c : ℂ} {r B : ℝ}
    (hr : 0<r) (hf : DifferentiableOn ℂ f (Metric.closedBall c r))
    (hB : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ B) :
    ‖deriv f c‖ ≤ B/r := by
  have hi := circleIntegral.norm_integral_le_of_norm_le_const
    (f := fun z : ℂ => (1/(z-c)^2:ℂ) • f z) (c:=c) (C:=1/r^2*B) hr.le
    (fun z hz => by
      have hdist : ‖z-c‖ = r := by simpa [dist_eq_norm] using (Metric.mem_sphere.mp hz)
      rw [norm_smul,norm_div,norm_one,norm_pow,hdist]
      exact mul_le_mul_of_nonneg_left (hB z hz) (by positivity))
  rw [hf.deriv_eq_smul_circleIntegral hr, norm_smul] at hi
  have hnorm : ‖(2 * (Real.pi:ℂ) * Complex.I)‖ = 2*Real.pi := by
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num
  rw [hnorm] at hi
  have h : (2*Real.pi)*‖deriv f c‖ ≤ (2*Real.pi)*(r*(1/r^2*B)) := by
    nlinarith only [hi]
  calc ‖deriv f c‖ ≤ r*(1/r^2*B) := (mul_le_mul_iff_of_pos_left (by positivity : 0<2*Real.pi)).mp h
    _ = B/r := by field_simp [hr.ne'] <;> ring

noncomputable def etaResidual (N : ℕ) (s : ℂ) : ℂ :=
  etaFactor s * riemannZeta s - etaPaired N s

theorem etaResidual_differentiableAt (N : ℕ) (s : ℂ) (hs : s≠1) :
    DifferentiableAt ℂ (etaResidual N) s := by
  have hlinear : HasDerivAt (fun z : ℂ => 1-z) (-1) s := (hasDerivAt_id s).const_sub 1
  have hpow := hlinear.const_cpow (c:=(2:ℂ)) (Or.inl (by norm_num))
  have hfactor : DifferentiableAt ℂ etaFactor s :=
    (hpow.const_sub 1).differentiableAt
  exact (hfactor.mul (differentiableAt_riemannZeta hs)).sub
    (etaPaired_hasDerivAt N s).differentiableAt

/-- An error-budget bound for the derivative of the genuine alternating
zeta residual. The disk stays inside the strip by independent inequalities.
No assumption on zeros or the real-part center is used. -/
theorem etaResidual_derivative_uniform (N : ℕ) (hN : 1≤N)
    (c : ℂ) (r a b T : ℝ)
    (hr : 0<r) (ha : 0<a) (hla : a≤c.re-r)
    (hub : c.re+r≤b) (hb : b<1) (ht : |c.im|+r≤T) :
    ‖deriv (etaResidual N) c‖ ≤ ((b+T)*((2*N+1:ℕ):ℝ)^(-a)/a)/r := by
  have bounds : ∀ z ∈ Metric.closedBall c r, a≤z.re ∧ z.re≤b ∧ |z.im|≤T := by
    intro z hz
    have hd : ‖z-c‖≤r := by simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hz)
    have hre := (Complex.abs_re_le_norm (z-c)).trans hd
    have him := (Complex.abs_im_le_norm (z-c)).trans hd
    simp only [sub_re,sub_im] at hre him
    have htr := abs_sub_le_iff.mp him
    constructor
    · linarith [(abs_le.mp hre).1]
    constructor
    · linarith [(abs_le.mp hre).2]
    · calc |z.im| = |(z.im-c.im)+c.im| := by rw [sub_add_cancel]
           _ ≤ |z.im-c.im|+|c.im| := abs_add_le _ _
           _ ≤ T := by linarith
  apply cauchy_derivative_budget hr
  · intro z hz
    have hzre := (bounds z hz).2.1.trans_lt hb
    have hne : z≠1 := by intro h; rw [h,one_re] at hzre; exact (lt_irrefl _ hzre)
    exact (etaResidual_differentiableAt N z hne).differentiableWithinAt
  · intro z hz
    have hzball : z ∈ Metric.closedBall c r := Metric.sphere_subset_closedBall hz
    obtain ⟨hl,hu,hi⟩ := bounds z hzball
    have hzre := hu.trans_lt hb
    have hne : z≠1 := by intro h; rw [h,one_re] at hzre; exact (lt_irrefl _ hzre)
    exact (etaPaired_tail_bound_next (ha.trans_le hl) hne N hN).trans
      (etaTailBudget_uniform N ha hl hu hi)

#print axioms cauchy_derivative_budget
#print axioms etaResidual_differentiableAt
#print axioms etaResidual_derivative_uniform
end ATK.BLEulerMaclaurin
