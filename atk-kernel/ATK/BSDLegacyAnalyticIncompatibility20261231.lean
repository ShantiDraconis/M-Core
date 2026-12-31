import ATK.LigacaoBSD

/-! Independently audit the mathematical consequences of the legacy
mvei-formal-public pinned definitions.  The actual source uses
L_series = 0, analyticRank = 0, pointCount = 0, and realPeriod = 0.
We do NOT import its axioms or claim a theorem for elliptic curves based
on these placeholders. These lemmas delimit impossible semantic
realizations of the original historical contracts. -/
namespace ATK.BSDLegacyAnalyticIncompatibility

theorem entire_zero_series_forces_identically_zero (F : ℂ → ℂ)
    (hF : Differentiable ℂ F)
    (hseries : ∀ s : ℂ, 3/2 < s.re → F s = 0) : F = 0 := by
  have hFa : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF.analyticAt z
  have hGa : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ := fun _ _ => analyticAt_const
  refine hFa.eq_of_eventuallyEq hGa (z₀ := 2) ?_
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by norm_num
  filter_upwards [hopen.mem_nhds hmem] with s hs
  exact hseries s hs

/-- Exact clash of the three original L_function contracts upon reducing
the pinned zero L-series and zero analytic-rank definitions. -/
theorem historical_L_axioms_no_realization :
    ¬ ∃ F : ℂ → ℂ,
      Differentiable ℂ F ∧
      (∀ s : ℂ, 3/2 < s.re → F s = 0) ∧
      ((deriv^[0] F) 1 ≠ 0) := by
  rintro ⟨F,hF,hseries,hnonzero⟩
  have h := entire_zero_series_forces_identically_zero F hF hseries
  apply hnonzero
  simp [h]

/-- The same obstruction holds at the first derivative, independently
of the contradictory analyticRank_spec axiom. -/
theorem historical_rank_one_derivative_impossible (F : ℂ → ℂ)
    (hF : Differentiable ℂ F)
    (hseries : ∀ s : ℂ, 3/2 < s.re → F s = 0) :
    deriv F 1 = 0 := by
  rw [entire_zero_series_forces_identically_zero F hF hseries]
  simp

/-- The actual p=2 specialization of the legacy trace formula with
pointCount = 0 violates the stated Hasse bound. -/
theorem historical_zero_point_count_hasse_impossible :
    ¬ ((|(2 : ℤ)+1-(0:ℤ)| : ℤ) : ℝ) ≤ 2 * Real.sqrt (2:ℝ) := by
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  norm_num
  nlinarith

set_option pp.fullNames true
#print axioms entire_zero_series_forces_identically_zero
#print axioms historical_L_axioms_no_realization
#print axioms historical_rank_one_derivative_impossible
#print axioms historical_zero_point_count_hasse_impossible
end ATK.BSDLegacyAnalyticIncompatibility
