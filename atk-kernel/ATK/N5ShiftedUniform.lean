import ATK.N5ShiftedWeights

open Real Complex MeasureTheory Set Filter Topology Metric
namespace ATK.N5ShiftedWeights

noncomputable def transform (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0:ℝ), (w u:ℂ)*Complex.cos (z*(u:ℂ))

/-- Integrability from a direct weighted envelope. -/
theorem transform_integrable {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0))
    {R K : ℝ} (hR : 0 ≤ R)
    (hb : ∀ u, 0 ≤ u → |w u| * Real.exp (R*u) ≤ K*Real.exp (-u))
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    Integrable (fun u : ℝ => (w u:ℂ)*Complex.cos (z*(u:ℂ))) (volume.restrict (Ioi 0)) := by
  have hK : IntegrableOn (fun u : ℝ => K*Real.exp (-u)) (Ioi 0) := by
    simpa only [IntegrableOn, neg_mul, one_mul] using (exp_neg_integrableOn_Ioi 0 one_pos).const_mul K
  refine Integrable.mono' hK ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact (Complex.continuous_ofReal.comp_continuousOn (hw.mono Ioi_subset_Ici_self)).mul
      (by fun_prop : Continuous fun u : ℝ => Complex.cos (z*(u:ℂ))).continuousOn
  · apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hc : ‖Complex.cos (z*(u:ℂ))‖ ≤ Real.exp (R*u) := by
      apply (ATK.N5SubquadraticGrowth.cosine_bound _).trans
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz hu0)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans (hb u hu0)

/-- Locally uniform convergence of shifted thermal cosine transforms for
every real starting temperature and every nonnegative increment. -/
theorem shifted_uniform (Phi : ℝ → ℝ) (hcont : ContinuousOn Phi (Ici 0))
    (hPhi : ∀ u, 0 ≤ u → |Phi u| ≤ 160 * Real.exp (u/2-3/2*Real.exp (2*u)))
    (s : ℝ) {d : ℝ} (hd : 0 ≤ d) (z0 : ℂ) (r : ℝ) :
    TendstoUniformlyOn (fun n : ℕ => transform (V Phi s d n))
      (transform (W Phi (s+d))) atTop (closedBall z0 r) := by
  set R : ℝ := ‖z0‖+|r|
  have hR : 0 ≤ R := by positivity
  let K := 160 * Real.exp ((s+d)^2+2/3*R*Real.sqrt R)
  have hCW (t : ℝ) : ContinuousOn (W Phi t) (Ici 0) :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (t*u^2)).continuousOn.mul hcont
  have hCV (n : ℕ) : ContinuousOn (V Phi s d n) (Ici 0) :=
    (hCW s).mul (by fun_prop : Continuous fun u : ℝ => Real.cosh (Real.sqrt (2*d/n)*u)^n).continuousOn
  have hbW (u : ℝ) (hu : 0 ≤ u) : |W Phi (s+d) u| * Real.exp (R*u) ≤ K*Real.exp (-u) :=
    ATK.N5SubquadraticGrowth.weight_bound Phi hPhi hu hR
  have hbV (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
      |V Phi s d n u| * Real.exp (R*u) ≤ K*Real.exp (-u) :=
    (mul_le_mul_of_nonneg_right (weight_domination Phi s hd n u) (Real.exp_pos _).le).trans (hbW u hu)
  have hD (n : ℕ) : IntegrableOn
      (fun u : ℝ => |V Phi s d n u-W Phi (s+d) u| * Real.exp (R*u)) (Ioi 0) := by
    have hK : IntegrableOn (fun u : ℝ => 2*K*Real.exp (-u)) (Ioi 0) := by
      simpa only [IntegrableOn, neg_mul, one_mul] using (exp_neg_integrableOn_Ioi 0 one_pos).const_mul (2*K)
    refine Integrable.mono' hK ?_ ?_
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      exact ((((hCV n).sub (hCW (s+d))).abs).mono Ioi_subset_Ici_self).mul
        (by fun_prop : Continuous fun u : ℝ => Real.exp (R*u)).continuousOn
    · apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ (|V Phi s d n u|+|W Phi (s+d) u|)*Real.exp (R*u) :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
        _ = |V Phi s d n u| * Real.exp (R*u)+|W Phi (s+d) u| * Real.exp (R*u) := by ring
        _ ≤ K*Real.exp (-u)+K*Real.exp (-u) := add_le_add (hbV n u hu0) (hbW u hu0)
        _ = _ := by ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(weighted_L1_limit Phi hcont hPhi s hd hR).eventually (gt_mem_nhds hε)] with n hn z hz
  have hzR : ‖z‖ ≤ R := by
    have h1 := mem_closedBall_iff_norm.mp hz
    have h2 : ‖z‖ ≤ ‖z-z0‖+‖z0‖ := by
      have h := norm_add_le (z-z0) z0
      simpa using h
    dsimp [R]
    linarith [le_abs_self r]
  have hIV := transform_integrable (hCV n) hR (hbV n) z hzR
  have hIW := transform_integrable (hCW (s+d)) hR hbW z hzR
  rw [dist_eq_norm, transform, transform, ← integral_sub hIW hIV]
  apply lt_of_le_of_lt _ hn
  apply norm_integral_le_of_norm_le (hD n)
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (ATK.N5SubquadraticGrowth.cosine_bound _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzR hu0)

end ATK.N5ShiftedWeights
#print axioms ATK.N5ShiftedWeights.transform
#print axioms ATK.N5ShiftedWeights.transform_integrable
#print axioms ATK.N5ShiftedWeights.shifted_uniform
