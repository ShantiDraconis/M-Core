import ATK.N5ThermalIntegralGrowth

open Real Complex MeasureTheory Set Filter Topology
namespace ATK.N5ShiftedWeights

/-- Recovered from CalorCosh at the historical project pin, adapted only
to the cached Mathlib 4.19 API. -/
theorem one_add_le_cosh (x : ℝ) : 1+x^2/2 ≤ Real.cosh x := by
  have h := Real.hasSum_cosh x
  have h2 := sum_le_hasSum (Finset.range 2) (fun i _ => by
    have : 0 ≤ x^(2*i) := by rw [pow_mul]; positivity
    positivity) h
  simpa [Finset.sum_range_succ] using h2

theorem cosh_pow_le {d : ℝ} (hd : 0 ≤ d) (n : ℕ) (u : ℝ) :
    Real.cosh (Real.sqrt (2*d/n)*u)^n ≤ Real.exp (d*u^2) := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, div_zero, Real.sqrt_zero, zero_mul, pow_zero]
    exact Real.one_le_exp (by positivity)
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    _ ≤ Real.exp ((Real.sqrt (2*d/n)*u)^2/2)^n :=
      pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) n
    _ = _ := by
      rw [← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (by positivity)]
      congr 1
      field_simp <;> ring

theorem tendsto_cosh_pow {d : ℝ} (hd : 0 ≤ d) (u : ℝ) :
    Tendsto (fun n : ℕ => Real.cosh (Real.sqrt (2*d/n)*u)^n) atTop (𝓝 (Real.exp (d*u^2))) := by
  have hlow := Real.tendsto_one_add_div_pow_exp (d*u^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h1 := one_add_le_cosh (Real.sqrt (2*d/n)*u)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have e : 2*d/n*u^2/2 = d*u^2/n := by field_simp <;> ring
    rw [e] at h1
    exact pow_le_pow_left₀ (by positivity) h1 n
  · exact Eventually.of_forall fun n => cosh_pow_le hd n u

noncomputable def W (Phi : ℝ → ℝ) (t u : ℝ) := Real.exp (t*u^2)*Phi u
noncomputable def V (Phi : ℝ → ℝ) (s d : ℝ) (n : ℕ) (u : ℝ) :=
    W Phi s u * Real.cosh (Real.sqrt (2*d/n)*u)^n

theorem weight_domination (Phi : ℝ → ℝ) (s : ℝ) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) (u : ℝ) :
    |V Phi s d n u| ≤ |W Phi (s+d) u| := by
  unfold V W
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    abs_of_pos (pow_pos (Real.cosh_pos _) n)]
  calc
    _ ≤ Real.exp (s*u^2)*|Phi u| *Real.exp (d*u^2) :=
      mul_le_mul_of_nonneg_left (cosh_pow_le hd n u) (by positivity)
    _ = _ := by have he : (s+d)*u^2 = s*u^2+d*u^2 := by ring
                rw [he, Real.exp_add]; ring

theorem weight_limit (Phi : ℝ → ℝ) (s : ℝ) {d : ℝ} (hd : 0 ≤ d) (u : ℝ) :
    Tendsto (fun n : ℕ => V Phi s d n u) atTop (𝓝 (W Phi (s+d) u)) := by
  have h := (tendsto_cosh_pow hd u).const_mul (W Phi s u)
  have he : W Phi s u * Real.exp (d*u^2) = W Phi (s+d) u := by
    unfold W
    rw [add_mul, Real.exp_add]
    ring
  rwa [he] at h

/-- A general thermal shift in weighted L1, not restricted to starting
parameter s=0. The new subquadratic bound supplies a single integrable
majorant at the final parameter s+d. -/
theorem weighted_L1_limit (Phi : ℝ → ℝ) (hcont : ContinuousOn Phi (Ici 0))
    (hPhi : ∀ u, 0 ≤ u → |Phi u| ≤ 160 * Real.exp (u/2-3/2*Real.exp (2*u)))
    (s : ℝ) {d R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ∫ u in Ioi (0:ℝ),
      |V Phi s d n u-W Phi (s+d) u| * Real.exp (R*u)) atTop (𝓝 0) := by
  let K := 160 * Real.exp ((s+d)^2+2/3*R*Real.sqrt R)
  have hK : IntegrableOn (fun u : ℝ => (2*K)*Real.exp (-u)) (Ioi 0) := by
    simpa only [IntegrableOn, neg_mul, one_mul] using (exp_neg_integrableOn_Ioi 0 one_pos).const_mul (2*K)
  have hCW (t : ℝ) : ContinuousOn (W Phi t) (Ici 0) :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (t*u^2)).continuousOn.mul hcont
  have hCV (n : ℕ) : ContinuousOn (V Phi s d n) (Ici 0) :=
    (hCW s).mul (by fun_prop : Continuous fun u : ℝ => Real.cosh (Real.sqrt (2*d/n)*u)^n).continuousOn
  have h := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
    (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun n u => |V Phi s d n u-W Phi (s+d) u| * Real.exp (R*u))
    (f := fun _ => (0:ℝ)) (fun u => 2*K*Real.exp (-u))
    (Eventually.of_forall fun n => ?_) ?_ hK ?_
  · simpa using h
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact ((((hCV n).sub (hCW (s+d))).abs).mono Ioi_subset_Ici_self).mul
      (by fun_prop : Continuous fun u : ℝ => Real.exp (R*u)).continuousOn
  · apply Eventually.of_forall
    intro n
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    have h1 := weight_domination Phi s hd n u
    have h2 := ATK.N5SubquadraticGrowth.weight_bound Phi hPhi (t:=s+d) (y:=R) (le_of_lt hu) hR
    have h3 := abs_sub (V Phi s d n u) (W Phi (s+d) u)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (2*|W Phi (s+d) u|)*Real.exp (R*u) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith
      _ = 2*(|W Phi (s+d) u| * Real.exp (R*u)) := by ring
      _ ≤ 2*(K*Real.exp (-u)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact h2
      _ = _ := by ring
  · apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu
    have h1 := (weight_limit Phi s hd u).sub_const (W Phi (s+d) u)
    have h2 := (h1.abs).mul_const (Real.exp (R*u))
    simpa using h2

end ATK.N5ShiftedWeights
#print axioms ATK.N5ShiftedWeights.one_add_le_cosh
#print axioms ATK.N5ShiftedWeights.cosh_pow_le
#print axioms ATK.N5ShiftedWeights.tendsto_cosh_pow
#print axioms ATK.N5ShiftedWeights.W
#print axioms ATK.N5ShiftedWeights.V
#print axioms ATK.N5ShiftedWeights.weight_domination
#print axioms ATK.N5ShiftedWeights.weight_limit
#print axioms ATK.N5ShiftedWeights.weighted_L1_limit
