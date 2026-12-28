import ATK.N5SubquadraticGrowth

open Real Complex MeasureTheory Set Filter Topology
namespace ATK.N5SubquadraticGrowth

/-- Uniform cosine envelope in the exact complex coordinate. -/
theorem cosine_bound (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  have hp : ‖Complex.exp (z*I)‖ ≤ Real.exp ‖z‖ := by
    calc
      _ ≤ Real.exp ‖z*I‖ := Complex.norm_exp_le_exp_norm _
      _ = _ := by simp
  have hn : ‖Complex.exp (-z*I)‖ ≤ Real.exp ‖z‖ := by
    calc
      _ ≤ Real.exp ‖-z*I‖ := Complex.norm_exp_le_exp_norm _
      _ = _ := by simp
  rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h := norm_add_le (Complex.exp (z*I)) (Complex.exp (-z*I))
  linarith

/-- Exact integral form used by ATK.DBN.H, with the original theta kernel
envelope as an explicit hypothesis. The integral bound is uniform for all
real thermal parameters; no restriction t≥0 or real-zero assumption. -/
theorem integral_growth (Phi : ℝ → ℝ)
    (hPhi : ∀ u, 0 ≤ u → |Phi u| ≤ 160 * Real.exp (u/2-3/2*Real.exp (2*u)))
    (t : ℝ) (z : ℂ) :
    ‖∫ u in Ioi (0 : ℝ), ((Real.exp (t*u^2)*Phi u : ℝ) : ℂ) *
      Complex.cos (z*(u:ℂ))‖ ≤
      160 * Real.exp (t^2+2/3*‖z‖*Real.sqrt ‖z‖) := by
  let K : ℝ := 160 * Real.exp (t^2+2/3*‖z‖*Real.sqrt ‖z‖)
  have hi : IntegrableOn (fun u : ℝ => K * Real.exp (-u)) (Ioi 0) := by
    simpa only [IntegrableOn, neg_mul, one_mul] using (exp_neg_integrableOn_Ioi 0 one_pos).const_mul K
  have hbound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖((Real.exp (t*u^2)*Phi u : ℝ) : ℂ)*Complex.cos (z*(u:ℂ))‖ ≤
        K * Real.exp (-u) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hcos : ‖Complex.cos (z*(u:ℂ))‖ ≤ Real.exp (‖z‖*u) := by
      refine (cosine_bound _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hcos (abs_nonneg _)).trans
      (weight_bound Phi hPhi hu0 (norm_nonneg z))
  calc
    _ ≤ ∫ u in Ioi (0:ℝ), K * Real.exp (-u) :=
      norm_integral_le_of_norm_le hi hbound
    _ = K := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    _ = _ := rfl

/-- The quotient of the exponent by the square of the radius tends to
zero; a growth bound just of order 2 would not provide this. -/
theorem exponent_subquadratic (t : ℝ) :
    Tendsto (fun R : ℝ => (t^2+2/3*R*Real.sqrt R)/R^2) atTop (𝓝 0) := by
  have hs : Tendsto Real.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max b 0 ^ 2)] with R hR
    have hb : 0 ≤ max b 0 := le_max_right _ _
    have ht : max b 0 ≤ Real.sqrt R := by
      exact Real.le_sqrt_of_sq_le hR
    exact (le_max_left _ _).trans ht
  have hi : Tendsto (fun R : ℝ => (Real.sqrt R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs
  have hq : Tendsto (fun R : ℝ => R⁻¹^2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).pow 2
  have hlim : Tendsto (fun R : ℝ => t^2 * R⁻¹^2 + (2/3:ℝ)*(Real.sqrt R)⁻¹)
      atTop (𝓝 0) := by
    simpa using (hq.const_mul (t^2)).add (hi.const_mul (2/3:ℝ))
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hsr : Real.sqrt R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR)
  have hsq := Real.sq_sqrt hR.le
  have hR' : R ≠ 0 := ne_of_gt hR
  have hmul : R * Real.sqrt R * Real.sqrt R = R^2 := by
    calc
      _ = R * (Real.sqrt R)^2 := by ring
      _ = _ := by rw [hsq]; ring
  have he : R * Real.sqrt R / R^2 = (Real.sqrt R)⁻¹ := by
    apply (div_eq_iff (pow_ne_zero _ hR')).2
    apply (eq_inv_mul_iff_mul_eq₀ hsr).2
    nlinarith [hmul]
  symm
  calc
    _ = t^2 / R^2 + (2/3:ℝ) * (R * Real.sqrt R / R^2) := by ring
    _ = _ := by rw [he]; simp [div_eq_mul_inv, inv_pow]

end ATK.N5SubquadraticGrowth
#print axioms ATK.N5SubquadraticGrowth.cosine_bound
#print axioms ATK.N5SubquadraticGrowth.integral_growth
#print axioms ATK.N5SubquadraticGrowth.exponent_subquadratic
