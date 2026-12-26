import ATK.PonteBSDRestante
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Norm
open WeierstrassCurve IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace ATK.PonteBSDRestante
open ATK.AtaqueBSD ATK.LigacaoBSDTestes
-- The singular cuspidal curve y² = x³.
def cusp : WeierstrassCurve ℚ := ⟨0,0,0,0,0⟩

theorem cusp_localPolynomial (R K : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra ℚ K] :
    (cusp.baseChange K).localPolynomial R = 1 := by
  classical
  let W := cusp.baseChange K
  have hd : (W.minimal R).Δ = 0 := by
    rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ]
    simp [W, cusp, WeierstrassCurve.map_Δ, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hc : (W.minimal R).c₄ = 0 := by
    rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_c₄]
    simp [W, cusp, WeierstrassCurve.map_c₄, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
  have hg : ¬ (W.minimal R).HasGoodReduction R := by
    intro h
    have h0 := h.goodReduction
    rw [hd, map_zero] at h0
    exact zero_ne_one h0
  have hm : ¬ (W.minimal R).HasMultiplicativeReduction R := by
    intro h
    have h0 := h.multiplicativeReduction
    rw [hc, map_zero] at h0
    exact zero_ne_one h0
  have hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R :=
    fun h => hm h.toHasMultiplicativeReduction
  change W.localPolynomial R = 1
  simp only [WeierstrassCurve.localPolynomial, hg, hm, hs, if_false]

theorem cusp_LFunction : cusp.LFunction = 1 := by
  classical
  have h (v : HeightOneSpectrum (𝓞 ℚ)) :
      (cusp.baseChange (v.adicCompletion ℚ)).localEulerFactor
        (v.adicCompletionIntegers ℚ) = 1 := by
    unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    rw [cusp_localPolynomial]
    have hi : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
      simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    simpa [hi]
  unfold WeierstrassCurve.LFunction
  simp_rw [h]
  simp [ArithmeticFunction.eulerProduct]

theorem cusp_teta (c x : ℝ) :
    teta cusp c x = (Real.exp (-(c*x)) : ℂ) := by
  unfold teta
  rw [tsum_eq_single 1]
  · simp [coef, cusp_LFunction]
  · intro n hn
    simp [coef, cusp_LFunction, ArithmeticFunction.one_apply_ne hn]

theorem modularidadeGeral_false : ¬ ModularidadeGeral := by
  intro h
  obtain ⟨c, ε, hc, hε, hM⟩ := h cusp
  have he : ‖ε‖ = 1 := by
    rcases hε with hε|hε <;> simp [hε]
  have hn : ∀ x : ℝ, 0 < x →
      Real.exp (-(c*(1/x))) = x^2 * Real.exp (-(c*x)) := by
    intro x hx
    have hh := congrArg norm (hM x hx)
    rw [cusp_teta, cusp_teta] at hh
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_pos hx, he, one_mul] using hh
  have hl : Tendsto (fun x : ℝ => Real.exp (-(c*(1/x)))) atTop (𝓝 1) := by
    have hi : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
    have hh := (tendsto_const_nhds (x := c)).mul hi
    simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp hh.neg)
  have hr : Tendsto (fun x : ℝ => x^2 * Real.exp (-(c*x))) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc)
  have eq : (fun x : ℝ => Real.exp (-(c*(1/x)))) =ᶠ[atTop]
      (fun x : ℝ => x^2 * Real.exp (-(c*x))) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact hn x hx
  exact one_ne_zero (tendsto_nhds_unique hl (hr.congr' eq.symm))
end ATK.PonteBSDRestante
#print axioms ATK.PonteBSDRestante.cusp_localPolynomial
#print axioms ATK.PonteBSDRestante.cusp_LFunction
#print axioms ATK.PonteBSDRestante.modularidadeGeral_false
