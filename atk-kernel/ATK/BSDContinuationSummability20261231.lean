import ATK.BSDContinuationBound

namespace ATK.BSDContinuationSummability
open ATK.LigacaoBSD ATK.LigacaoBSDTestes Filter Topology Complex

/-- Native continuation includes equality with the totalized Dirichlet sum
on the entire half-plane. Divergence at any point there would make the
analytic function identically zero on an open strip. Thus the absolute
convergence hypothesis follows from continuation itself, not Hasse. -/
theorem summable_of_continuation {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : Continuacao E F) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s := by
  by_contra hbad
  let t : ℂ := ((3 / 2 + s.re) / 2 : ℝ)
  have ht₁ : 3 / 2 < t.re := by simp [t]; linarith
  have ht₂ : t.re < s.re := by simp [t]; linarith
  have h₁ : {z : ℂ | 3 / 2 < z.re} ∈ 𝓝 t :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ht₁
  have h₂ : {z : ℂ | z.re < s.re} ∈ 𝓝 t :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds ht₂
  have hloc : F =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [h₁,h₂] with z hz₁ hz₂
    have hns : ¬ LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) z := by
      intro hh
      exact hbad (LSeriesSummable.of_re_le_re hz₂.le hh)
    rw [hF.2 z hz₁]
    exact LSeries.eq_zero_of_not_LSeriesSummable _ _ hns
  have hzero : F = fun _ => 0 :=
    AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hF.1.analyticAt z)
      (fun _ _ => analyticAt_const) hloc
  exact zero_nao_e_continuacao (ATK.BSDDirichletBound.lSeries_summable_four E) (hzero ▸ hF)

#print axioms summable_of_continuation
end ATK.BSDContinuationSummability
