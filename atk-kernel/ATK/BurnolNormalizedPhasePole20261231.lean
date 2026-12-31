import ATK.BurnolZetaPhase20261231
open Filter Topology Complex MeasureTheory
namespace ATK.BurnolNormalizedPhasePole
open ATK.BurnolSpectralRemainder ATK.BurnolZetaPhase

noncomputable def pole (γ ε y : ℝ) : ℂ :=
  onLine γ y / ((ε:ℂ)+(y:ℂ)*I)
noncomputable def frozenPole (γ ε y : ℝ) : ℂ :=
  onLine γ 0 / ((ε:ℂ)+(y:ℂ)*I)

theorem pole_sq (γ ε y : ℝ) :
    ‖pole γ ε y‖^2=(ε^2+y^2)⁻¹ := by
  unfold pole
  rw [norm_div,onLine_unit,div_pow,one_pow,←Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

theorem cauchy_density_scale {ε : ℝ} (hε : ε≠0) (y : ℝ) :
    (ε^2+y^2)⁻¹ = ε⁻¹^2 * (1+(ε⁻¹*y)^2)⁻¹ := by
  by_cases h : ε^2+y^2=0
  · exfalso
    have hp : 0<ε^2 := sq_pos_of_ne_zero hε
    nlinarith [sq_nonneg y]
  · have h' : 1+(ε⁻¹*y)^2≠0 := by positivity
    field_simp [hε,h,h']

/-- Actual phase pole has the exact divergent mass π/ε. -/
theorem pole_mass (γ : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∫ y : ℝ, ‖pole γ ε y‖^2 = Real.pi/ε := by
  simp_rw [pole_sq,cauchy_density_scale hε.ne']
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.mpr hε)]
  field_simp

theorem pole_sq_integrable (γ : ℝ) {ε : ℝ} (hε : 0<ε) :
    Integrable (fun y : ℝ => ‖pole γ ε y‖^2) := by
  simp_rw [pole_sq,cauchy_density_scale hε.ne']
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hε.ne')).const_mul _

theorem phase_error_eq (γ ε y : ℝ) :
    pole γ ε y - frozenPole γ ε y = quotient (onLine γ) ε y := by
  unfold pole frozenPole quotient
  rw [sub_div]

/-- Uniform finite error budget from the genuine zeta phase, not merely
the statement that its regulator has a limit. -/
theorem phase_error_budget (γ : ℝ) :
    ∃ C : ℝ, 0≤ C ∧ ∀ ε : ℝ, 0<ε →
      Integrable (fun y : ℝ => ‖pole γ ε y - frozenPole γ ε y‖^2) ∧
      (∫ y : ℝ, ‖pole γ ε y - frozenPole γ ε y‖^2) ≤ C := by
  obtain ⟨L,hL,hLip⟩ := onLine_lipschitz_from_origin γ
  have hm : Measurable (onLine γ) :=
    (show Differentiable ℝ (onLine γ) from onLine_diff γ).continuous.measurable
  refine ⟨(8+2*L^2)*Real.pi,by positivity,?_⟩
  intro ε he
  simp_rw [phase_error_eq]
  have hi := remainder_sq_integrable (onLine γ) L hL
      (fun y => (onLine_unit γ y).le) hLip hm he
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ y : ℝ, (8+2*L^2)/(1+y^2) :=
      integral_mono hi (envelope_integrable L)
        (fun y => remainder_norm_bound (onLine γ) L hL
          (fun z => (onLine_unit γ z).le) hLip y (Or.inl he.ne'))
    _ = _ := by simp_rw [div_eq_mul_inv,integral_const_mul,integral_univ_inv_one_add_sq]

/-- After the exact regulator normalization, the pole keeps mass π while
the genuine phase-subtracted L² error disappears with an explicit O(ε)
integral bound. This is not a claim about co-Poisson orthogonality. -/
theorem normalized_phase_error_limit (γ : ℝ) (e : ℕ→ℝ)
    (hepos : ∀ n, 0<e n) (he : Tendsto e atTop (𝓝 0)) :
    (∀ n, e n * (∫ y : ℝ, ‖pole γ (e n) y‖^2)=Real.pi) ∧
    Tendsto (fun n => e n * (∫ y : ℝ, ‖pole γ (e n) y - frozenPole γ (e n) y‖^2))
      atTop (𝓝 0) := by
  constructor
  · intro n
    rw [pole_mass γ (hepos n)]
    field_simp [(hepos n).ne']
  · obtain ⟨C,hC,h⟩ := phase_error_budget γ
    apply squeeze_zero (fun n => mul_nonneg (hepos n).le (integral_nonneg fun y => sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left (h (e n) (hepos n)).2 (hepos n).le)
    simpa using he.mul_const C

#print axioms pole_sq
#print axioms cauchy_density_scale
#print axioms pole_mass
#print axioms pole_sq_integrable
#print axioms phase_error_eq
#print axioms phase_error_budget
#print axioms normalized_phase_error_limit
end ATK.BurnolNormalizedPhasePole
