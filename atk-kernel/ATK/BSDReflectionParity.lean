import ATK.BSDGZKTrace
open scoped Topology
open Filter
namespace ATK.BSDReflectionParity
theorem order_sign (f : ℂ → ℂ) (ε : ℂ) (n : ℕ)
    (hf : AnalyticAt ℂ f 1) (hn : analyticOrderAt f 1 = n)
    (hs : ∀ z, f z = ε * f (2 - z)) : ε * (-1 : ℂ) ^ n = 1 := by
  obtain ⟨g, hg, hg1, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hn
  have ht : Tendsto (fun z : ℂ => 2 - z) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun z : ℂ => 2-z) := by fun_prop
    have he : (2:ℂ)-1=1 := by norm_num
    simpa [he] using (hc.continuousAt (x := (1:ℂ))).tendsto
  have hfg' := ht.eventually hfg
  have hp : (fun z : ℂ => g z) =ᶠ[𝓝[≠] 1]
      (fun z => ε * (-1 : ℂ)^n * g (2-z)) := by
    filter_upwards [hfg.filter_mono nhdsWithin_le_nhds, hfg'.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z h1 h2 hz
    have he := hs z
    rw [h1,h2] at he
    simp only [smul_eq_mul] at he
    have hh : 2 - z - 1 = (-1 : ℂ) * (z - 1) := by ring
    rw [hh, mul_pow] at he
    have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    apply mul_left_cancel₀ (pow_ne_zero n hz')
    calc
      (z-1)^n * g z = ε * ((-1:ℂ)^n * (z-1)^n * g (2-z)) := he
      _ = (z-1)^n * (ε * (-1 : ℂ)^n * g (2-z)) := by ring
  have hleft : Tendsto g (𝓝[≠] (1:ℂ)) (𝓝 (g 1)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun z : ℂ => ε * (-1 : ℂ)^n * g (2-z))
      (𝓝[≠] (1:ℂ)) (𝓝 (ε * (-1 : ℂ)^n * g 1)) :=
    (tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp ht)).mono_left nhdsWithin_le_nhds
  have h := tendsto_nhds_unique hleft (hright.congr' hp.symm)
  apply mul_right_cancel₀ hg1
  simpa using h.symm

/-- Actual continuation times a nonvanishing analytic completion factor:
the central order is preserved, and reflection determines its sign. -/
theorem actual_order_sign (E : ATK.LigacaoBSD.CurvaQ)
    {F A : ℂ → ℂ} (hF : ATK.LigacaoBSD.Continuacao E.1 F)
    (hA : AnalyticAt ℂ A 1) (hA1 : A 1 ≠ 0) (ε : ℂ)
    (hs : ∀ z, A z * F z = ε * (A (2-z) * F (2-z))) :
    ε * (-1 : ℂ) ^ ATK.BSDRefinada.modeloCompleto.analyticRank E = 1 := by
  have h := hF.1.analyticAt 1
  have hn : analyticOrderAt (A * F) 1 =
      (ATK.BSDRefinada.modeloCompleto.analyticRank E : ℕ∞) := by
    rw [analyticOrderAt_mul hA h, hA.analyticOrderAt_eq_zero.mpr hA1, zero_add]
    exact (ATK.BSDGZKTrace.analyticRank_cast_of_continuacao E hF).symm
  exact order_sign (A * F) ε _ (hA.mul h) hn hs

theorem actual_order_even_of_plus (E : ATK.LigacaoBSD.CurvaQ)
    {F A : ℂ → ℂ} (hF : ATK.LigacaoBSD.Continuacao E.1 F)
    (hA : AnalyticAt ℂ A 1) (hA1 : A 1 ≠ 0)
    (hs : ∀ z, A z * F z = A (2-z) * F (2-z)) :
    Even (ATK.BSDRefinada.modeloCompleto.analyticRank E) := by
  have h := actual_order_sign E hF hA hA1 1 (by simpa using hs)
  rcases Nat.even_or_odd (ATK.BSDRefinada.modeloCompleto.analyticRank E) with he | ho
  · exact he
  · rw [ho.neg_one_pow] at h
    norm_num at h

theorem actual_order_odd_of_minus (E : ATK.LigacaoBSD.CurvaQ)
    {F A : ℂ → ℂ} (hF : ATK.LigacaoBSD.Continuacao E.1 F)
    (hA : AnalyticAt ℂ A 1) (hA1 : A 1 ≠ 0)
    (hs : ∀ z, A z * F z = - (A (2-z) * F (2-z))) :
    Odd (ATK.BSDRefinada.modeloCompleto.analyticRank E) := by
  have h := actual_order_sign E hF hA hA1 (-1) (by simpa using hs)
  rcases Nat.even_or_odd (ATK.BSDRefinada.modeloCompleto.analyticRank E) with he | ho
  · rw [he.neg_one_pow] at h
    norm_num at h
  · exact ho

open ATK.BSDGZKTrace WeierstrassCurve WeierstrassCurve.Affine
/-- In a low-order branch, determine the analytic rank by the genuine
functional-equation sign, then fill the existing trace-line rank consumer.
The Heegner extension and signed rationalized point are still hypotheses. -/
theorem b6_of_functional_sign (E : ATK.LigacaoBSD.CurvaQ)
    {F A : ℂ → ℂ} (hF : ATK.LigacaoBSD.Continuacao E.1 F)
    (hA : AnalyticAt ℂ A 1) (hA1 : A 1 ≠ 0)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ z, A z * F z = ε * (A (2-z) * F (2-z)))
    (K : Type*) [Field K] [Algebra ℚ K] [IsGalois ℚ K] [DecidableEq K]
    (σ : K ≃ₐ[ℚ] K)
    (hg : ∀ τ : K ≃ₐ[ℚ] K, τ = (1 : K ≃ₐ[ℚ] K) ∨ τ = σ)
    (hr : Module.finrank ℚ (RatPoints (E.1.baseChange K).toAffine.Point) = 1)
    (P : RatPoints (E.1.baseChange K).toAffine.Point) (hP : P ≠ 0)
    (ha : ATK.BSDRefinada.modeloCompleto.analyticRank E ≤ 1)
    (hsgn : ratMap (Point.map (W' := E.1) (σ : K →ₐ[ℚ] K)) P =
      if ε = 1 then -P else P) :
    ATK.BSDRefinada.modeloCompleto.rank E =
      ATK.BSDRefinada.modeloCompleto.analyticRank E := by
  apply b6_case_of_quadratic_line E K σ hg hr P hP ha
  rcases hε with he | he
  · have hp := actual_order_even_of_plus E hF hA hA1 (by simpa [he] using hs)
    have h0 : ATK.BSDRefinada.modeloCompleto.analyticRank E = 0 := by
      obtain ⟨m, hm⟩ := hp
      omega
    simpa [h0, he] using hsgn
  · have hp := actual_order_odd_of_minus E hF hA hA1 (by simpa [he] using hs)
    have h1 : ATK.BSDRefinada.modeloCompleto.analyticRank E = 1 := by
      obtain ⟨m, hm⟩ := hp
      omega
    have hne : (-1 : ℂ) ≠ 1 := by norm_num
    simpa [h1, he, hne] using hsgn

end ATK.BSDReflectionParity
#print axioms ATK.BSDReflectionParity.order_sign
#print axioms ATK.BSDReflectionParity.actual_order_sign
#print axioms ATK.BSDReflectionParity.actual_order_even_of_plus
#print axioms ATK.BSDReflectionParity.actual_order_odd_of_minus

#print axioms ATK.BSDReflectionParity.b6_of_functional_sign
