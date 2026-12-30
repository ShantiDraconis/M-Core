import ATK.EtaDerivativeTailBudget
namespace ATK.BLEulerMaclaurin
open Complex

theorem etaFactor_differentiableAt (s : ℂ) : DifferentiableAt ℂ etaFactor s := by
  have hlinear : HasDerivAt (fun z : ℂ => 1-z) (-1) s := (hasDerivAt_id s).const_sub 1
  have hpow := hlinear.const_cpow (c:=(2:ℂ)) (Or.inl (by norm_num))
  exact (hpow.const_sub 1).differentiableAt

theorem etaResidual_deriv_eq (N : ℕ) (s : ℂ) (hs : s≠1) :
    deriv (etaResidual N) s =
      deriv (fun z => etaFactor z * riemannZeta z) s -
        ∑ n ∈ Finset.range N, etaModeDerivative n s := by
  have hf := (etaFactor_differentiableAt s).mul (differentiableAt_riemannZeta hs)
  exact (hf.hasDerivAt.sub (etaPaired_hasDerivAt N s)).deriv

theorem etaActualDerivative_error_uniform (N : ℕ) (hN : 1≤N)
    (c : ℂ) (r a b T : ℝ)
    (hr : 0<r) (ha : 0<a) (hla : a≤c.re-r)
    (hub : c.re+r≤b) (hb : b<1) (ht : |c.im|+r≤T) :
    ‖deriv (fun z => etaFactor z * riemannZeta z) c -
      ∑ n ∈ Finset.range N, etaModeDerivative n c‖ ≤
      ((b+T)*((2*N+1:ℕ):ℝ)^(-a)/a)/r := by
  have hc : c≠1 := by
    intro h
    have he := congrArg Complex.re h
    rw [Complex.one_re] at he
    linarith
  rw [← etaResidual_deriv_eq N c hc]
  exact etaResidual_derivative_uniform N hN c r a b T hr ha hla hub hb ht

/-- Same derivative certificate directly for zeta, without dividing by a
possibly vanishing denominator: the substrip proves its positive margin. -/
theorem zetaActualDerivative_error_uniform (N : ℕ) (hN : 1≤N)
    (c : ℂ) (r a b T : ℝ)
    (hr : 0<r) (ha : 0<a) (hla : a≤c.re-r)
    (hub : c.re+r≤b) (hb : b<1) (ht : |c.im|+r≤T) :
    ‖deriv (fun z => riemannZeta z - etaQuotient N z) c‖ ≤
      (((b+T)*((2*N+1:ℕ):ℝ)^(-a)/a)/((2:ℝ)^(1-b)-1))/r := by
  have bounds : ∀ z ∈ Metric.closedBall c r, a≤z.re ∧ z.re≤b ∧ |z.im|≤T := by
    intro z hz
    have hd : ‖z-c‖≤r := by simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hz)
    have hre := (Complex.abs_re_le_norm (z-c)).trans hd
    have him := (Complex.abs_im_le_norm (z-c)).trans hd
    simp only [sub_re,sub_im] at hre him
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
    have hne : z≠1 := by
      intro h
      rw [h,one_re] at hzre
      exact (lt_irrefl _ hzre)
    have hd : DifferentiableAt ℂ (etaQuotient N) z :=
      (etaPaired_hasDerivAt N z).differentiableAt.div
        (etaFactor_differentiableAt z) (etaFactor_ne_zero_of_strip hzre)
    exact ((differentiableAt_riemannZeta hne).sub hd).differentiableWithinAt
  · intro z hz
    obtain ⟨hl,hu,hi⟩ := bounds z (Metric.sphere_subset_closedBall hz)
    exact zeta_etaQuotient_uniform N hN ha hl hu hb hi

#print axioms etaFactor_differentiableAt
#print axioms etaResidual_deriv_eq
#print axioms etaActualDerivative_error_uniform
#print axioms zetaActualDerivative_error_uniform
end ATK.BLEulerMaclaurin
