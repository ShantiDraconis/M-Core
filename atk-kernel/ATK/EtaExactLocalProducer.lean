import ATK.EtaDerivativeActualBound

namespace ATK.BLEulerMaclaurin
open Complex

theorem etaFactor_hasDerivAt_exact (s : ℂ) :
    HasDerivAt etaFactor ((2 : ℂ)^(1-s) * Complex.log 2) s := by
  have hlinear : HasDerivAt (fun z : ℂ => 1-z) (-1) s :=
    (hasDerivAt_id s).const_sub 1
  have hpow := hlinear.const_cpow (c:=(2:ℂ)) (Or.inl (by norm_num))
  convert hpow.const_sub 1 using 1
  · rfl
  · ring

theorem etaQuotient_hasDerivAt_exact (N : ℕ) (s : ℂ) (hs : s.re < 1) :
    HasDerivAt (etaQuotient N)
      (((∑ n ∈ Finset.range N, etaModeDerivative n s) * etaFactor s -
         etaPaired N s * ((2:ℂ)^(1-s) * Complex.log 2)) / etaFactor s ^ 2) s := by
  exact (etaPaired_hasDerivAt N s).div (etaFactor_hasDerivAt_exact s)
    (etaFactor_ne_zero_of_strip hs)

noncomputable def etaQuotientDerivative (N : ℕ) (s : ℂ) : ℂ :=
  ((∑ n ∈ Finset.range N, etaModeDerivative n s) * etaFactor s -
    etaPaired N s * ((2:ℂ)^(1-s) * Complex.log 2)) / etaFactor s ^ 2

theorem zetaDerivative_reconstructed_error (N : ℕ) (hN : 1≤N)
    (c : ℂ) (r a b T : ℝ)
    (hr : 0<r) (ha : 0<a) (hla : a≤c.re-r)
    (hub : c.re+r≤b) (hb : b<1) (ht : |c.im|+r≤T) :
    ‖deriv riemannZeta c - etaQuotientDerivative N c‖ ≤
      (((b+T)*((2*N+1:ℕ):ℝ)^(-a)/a)/((2:ℝ)^(1-b)-1))/r := by
  have hc : c.re < 1 := by linarith
  have hne : c ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hc
    exact (lt_irrefl _ hc)
  have hQ := etaQuotient_hasDerivAt_exact N c hc
  have hz := (differentiableAt_riemannZeta hne).hasDerivAt
  have hd := (hz.sub hQ).deriv
  have h := zetaActualDerivative_error_uniform N hN c r a b T hr ha hla hub hb ht
  change ‖deriv (riemannZeta - etaQuotient N) c‖ ≤ _ at h
  rw [hd] at h
  exact h

/-- A strict margin over the full derivative-tail budget establishes
nonvanishing of the actual derivative, with no zero or location assumed. -/
theorem zetaDerivative_ne_zero_of_finite_margin (N : ℕ) (hN : 1≤N)
    (c : ℂ) (r a b T : ℝ)
    (hr : 0<r) (ha : 0<a) (hla : a≤c.re-r)
    (hub : c.re+r≤b) (hb : b<1) (ht : |c.im|+r≤T)
    (hm : (((b+T)*((2*N+1:ℕ):ℝ)^(-a)/a)/((2:ℝ)^(1-b)-1))/r <
      ‖etaQuotientDerivative N c‖) :
    deriv riemannZeta c ≠ 0 := by
  intro hzero
  have h := zetaDerivative_reconstructed_error N hN c r a b T hr ha hla hub hb ht
  rw [hzero,zero_sub,norm_neg] at h
  exact (not_lt_of_ge h) hm

theorem zeta_ne_zero_of_finite_margin (N : ℕ) (hN : 1≤N)
    (c : ℂ) (a b T : ℝ) (ha : 0<a) (hla : a≤c.re)
    (hub : c.re≤b) (hb : b<1) (ht : |c.im|≤T)
    (hm : ((b+T)*((2*N+1:ℕ):ℝ)^(-a)/a) / ((2:ℝ)^(1-b)-1) <
      ‖etaQuotient N c‖) : riemannZeta c ≠ 0 := by
  intro hz
  have h := zeta_etaQuotient_uniform N hN ha hla hub hb ht
  rw [hz,zero_sub,norm_neg] at h
  exact (not_lt_of_ge h) hm

/-- Retain both oriented real coordinates of the exact residual. The
same certified error budget simultaneously controls both; they are
not independent terminal hypotheses. -/
theorem etaResidual_coordinates_budget (N : ℕ) (hN : 1≤N)
    (s : ℂ) (a b T : ℝ) (ha : 0<a) (hla : a≤s.re)
    (hub : s.re≤b) (hb : b<1) (ht : |s.im|≤T) :
    |(etaResidual N s).re| ≤ (b+T)*((2*N+1:ℕ):ℝ)^(-a)/a ∧
    |(etaResidual N s).im| ≤ (b+T)*((2*N+1:ℕ):ℝ)^(-a)/a := by
  have hne : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hub
    linarith
  have h : ‖etaResidual N s‖ ≤ (b+T)*((2*N+1:ℕ):ℝ)^(-a)/a :=
    (etaPaired_tail_bound_next (ha.trans_le hla) hne N hN).trans
      (etaTailBudget_uniform N ha hla hub ht)
  exact ⟨(Complex.abs_re_le_norm _).trans h,
    (Complex.abs_im_le_norm _).trans h⟩

/-- The two components of the derivative error are also consequences of
one norm estimate, with unchanged geometric and asymptotic parameters. -/
theorem zetaDerivative_coordinates_budget (N : ℕ) (hN : 1≤N)
    (c : ℂ) (r a b T : ℝ)
    (hr : 0<r) (ha : 0<a) (hla : a≤c.re-r)
    (hub : c.re+r≤b) (hb : b<1) (ht : |c.im|+r≤T) :
    |(deriv riemannZeta c - etaQuotientDerivative N c).re| ≤
      (((b+T)*((2*N+1:ℕ):ℝ)^(-a)/a)/((2:ℝ)^(1-b)-1))/r ∧
    |(deriv riemannZeta c - etaQuotientDerivative N c).im| ≤
      (((b+T)*((2*N+1:ℕ):ℝ)^(-a)/a)/((2:ℝ)^(1-b)-1))/r := by
  have h := zetaDerivative_reconstructed_error N hN c r a b T hr ha hla hub hb ht
  exact ⟨(Complex.abs_re_le_norm _).trans h,
    (Complex.abs_im_le_norm _).trans h⟩

#print axioms etaResidual_coordinates_budget
#print axioms zetaDerivative_coordinates_budget
#print axioms etaFactor_hasDerivAt_exact
#print axioms etaQuotient_hasDerivAt_exact
#print axioms zetaDerivative_reconstructed_error
#print axioms zetaDerivative_ne_zero_of_finite_margin
#print axioms zeta_ne_zero_of_finite_margin
end ATK.BLEulerMaclaurin
