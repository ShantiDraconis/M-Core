import ATK.N5ShiftedUniform

open Real Complex MeasureTheory Set Filter Topology Metric
namespace ATK.N5ShiftedWeights

noncomputable def fixedWeight (Phi : ℝ → ℝ) (s a : ℝ) (n : ℕ) (u : ℝ) :=
  W Phi s u * Real.cosh (a*u)^n

noncomputable def shiftAverage (a : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (F (z+a*I)+F (z-a*I))/2

/-- Recovered cosine shift identity from CalorCosh. -/
theorem cosine_shift_identity (z : ℂ) (a u : ℝ) :
    Complex.cos ((z+a*I)*u)+Complex.cos ((z-a*I)*u) =
      2*((Real.cosh (a*u) : ℝ):ℂ)*Complex.cos (z*u) := by
  have e1 : (z+a*I)*u = z*u+((a*u:ℝ):ℂ)*I := by push_cast; ring
  have e2 : (z-a*I)*u = z*u-((a*u:ℝ):ℂ)*I := by push_cast; ring
  rw [e1,e2,Complex.cos_add,Complex.cos_sub,Complex.cos_mul_I,Complex.ofReal_cosh]
  ring

theorem fixed_weight_envelope (Phi : ℝ → ℝ)
    (hPhi : ∀ u, 0 ≤ u → |Phi u| ≤ 160*Real.exp (u/2-3/2*Real.exp (2*u)))
    (s a : ℝ) (n : ℕ) {R u : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) :
    |fixedWeight Phi s a n u| * Real.exp (R*u) ≤
      160*Real.exp ((s+(n:ℝ)*a^2/2)^2+2/3*R*Real.sqrt R)*Real.exp (-u) := by
  have hc : Real.cosh (a*u)^n ≤ Real.exp (((n:ℝ)*a^2/2)*u^2) := by
    calc
      _ ≤ Real.exp ((a*u)^2/2)^n :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) n
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hW : |fixedWeight Phi s a n u| ≤ |W Phi (s+(n:ℝ)*a^2/2) u| := by
    unfold fixedWeight W
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      abs_of_pos (pow_pos (Real.cosh_pos _) n)]
    calc
      _ ≤ Real.exp (s*u^2)*|Phi u| * Real.exp (((n:ℝ)*a^2/2)*u^2) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by rw [add_mul, Real.exp_add]; ring
  exact (mul_le_mul_of_nonneg_right hW (Real.exp_pos _).le).trans
    (ATK.N5SubquadraticGrowth.weight_bound Phi hPhi hu hR)

theorem fixed_integrable (Phi : ℝ → ℝ) (hcont : ContinuousOn Phi (Ici 0))
    (hPhi : ∀ u, 0 ≤ u → |Phi u| ≤ 160*Real.exp (u/2-3/2*Real.exp (2*u)))
    (s a : ℝ) (n : ℕ) (z : ℂ) :
    Integrable (fun u : ℝ => (fixedWeight Phi s a n u:ℂ)*Complex.cos (z*(u:ℂ)))
      (volume.restrict (Ioi 0)) := by
  have hCW : ContinuousOn (W Phi s) (Ici 0) :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (s*u^2)).continuousOn.mul hcont
  have hCV : ContinuousOn (fixedWeight Phi s a n) (Ici 0) :=
    hCW.mul (by fun_prop : Continuous fun u : ℝ => Real.cosh (a*u)^n).continuousOn
  exact transform_integrable hCV (norm_nonneg z)
    (fun u hu => fixed_weight_envelope Phi hPhi s a n (norm_nonneg z) hu) z le_rfl

/-- Exact shift-average operation at every thermal starting point. -/
theorem fixed_transform_succ (Phi : ℝ → ℝ) (hcont : ContinuousOn Phi (Ici 0))
    (hPhi : ∀ u, 0 ≤ u → |Phi u| ≤ 160*Real.exp (u/2-3/2*Real.exp (2*u)))
    (s a : ℝ) (n : ℕ) (z : ℂ) :
    transform (fixedWeight Phi s a (n+1)) z =
      shiftAverage a (transform (fixedWeight Phi s a n)) z := by
  unfold shiftAverage transform
  rw [← integral_add (fixed_integrable Phi hcont hPhi s a n _)
    (fixed_integrable Phi hcont hPhi s a n _), ← integral_div]
  congr 1
  funext u
  rw [← mul_add, cosine_shift_identity]
  simp only [fixedWeight, pow_succ]
  push_cast
  ring

theorem fixed_transform_iterate (Phi : ℝ → ℝ) (hcont : ContinuousOn Phi (Ici 0))
    (hPhi : ∀ u, 0 ≤ u → |Phi u| ≤ 160*Real.exp (u/2-3/2*Real.exp (2*u)))
    (s a : ℝ) (n : ℕ) :
    transform (fixedWeight Phi s a n) =
      (shiftAverage a)^[n] (transform (W Phi s)) := by
  induction n with
  | zero =>
    funext z
    unfold transform fixedWeight
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext z
    exact fixed_transform_succ Phi hcont hPhi s a n z

/-- The exact discrete heat scheme converges from every starting point;
this closes the analytic transport part of N5, modulo identification of
the original Phi and the official kernel replay. -/
theorem shifted_heat_scheme (Phi : ℝ → ℝ) (hcont : ContinuousOn Phi (Ici 0))
    (hPhi : ∀ u, 0 ≤ u → |Phi u| ≤ 160*Real.exp (u/2-3/2*Real.exp (2*u)))
    (s : ℝ) {d : ℝ} (hd : 0 ≤ d) (z0 : ℂ) (r : ℝ) :
    TendstoUniformlyOn
      (fun n : ℕ => (shiftAverage (Real.sqrt (2*d/n)))^[n] (transform (W Phi s)))
      (transform (W Phi (s+d))) atTop (closedBall z0 r) := by
  have h := shifted_uniform Phi hcont hPhi s hd z0 r
  apply h.congr
  filter_upwards [] with n
  intro z hz
  change transform (fixedWeight Phi s (Real.sqrt (2*d/n)) n) z = _
  rw [fixed_transform_iterate Phi hcont hPhi]

end ATK.N5ShiftedWeights
#print axioms ATK.N5ShiftedWeights.fixedWeight
#print axioms ATK.N5ShiftedWeights.shiftAverage
#print axioms ATK.N5ShiftedWeights.cosine_shift_identity
#print axioms ATK.N5ShiftedWeights.fixed_weight_envelope
#print axioms ATK.N5ShiftedWeights.fixed_integrable
#print axioms ATK.N5ShiftedWeights.fixed_transform_succ
#print axioms ATK.N5ShiftedWeights.fixed_transform_iterate
#print axioms ATK.N5ShiftedWeights.shifted_heat_scheme
