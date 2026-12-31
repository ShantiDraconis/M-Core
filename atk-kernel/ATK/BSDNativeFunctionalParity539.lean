import ATK.BSDContinuationBound

/-! A concrete analytic-order parity route for the original local root
number consumers. The genuine continued L-function and actual central
functional equation are fixed; the equation itself is not presumed
universally proved. A continuous multiplier with central value one
permits gamma/conductor factors without altering the central parity. -/
namespace ATK.BSDNativeFunctionalParity539
open Filter Topology WeierstrassCurve ATK.LigacaoBSD ATK.L4Base
open scoped ENNReal

/-- A reflection with a nonvanishing normalized multiplier fixes the
central vanishing-order parity. Proved from the analytic factorization
and the actual punctured-neighborhood limit, not from BSD. -/
theorem reflection_order_sign {F w : ℂ → ℂ} {r : ℕ} {eps : ℂ}
    (ha : AnalyticAt ℂ F 1) (ho : analyticOrderAt F 1 = r)
    (hw : ContinuousAt w 1) (hw1 : w 1=1)
    (heq : ∀ᶠ s in 𝓝 (1:ℂ), F s = eps*w s*F (2-s)) :
    eps*(-1:ℂ)^r=1 := by
  obtain ⟨g,hg,hg1,hfac⟩ := (ha.analyticOrderAt_eq_natCast.mp ho)
  have hfac' : ∀ᶠ s in 𝓝 (1:ℂ), F s=(s-1)^r*g s := by
    simpa only [smul_eq_mul] using hfac
  have hflip : Tendsto (fun s : ℂ => 2-s) (𝓝 (1:ℂ)) (𝓝 (1:ℂ)) := by
    have hc : Continuous (fun s : ℂ => 2-s) := by fun_prop
    convert hc.tendsto (1:ℂ) using 1 <;> norm_num
  have hf : Tendsto (fun s : ℂ => 2-s) (𝓝[≠] (1:ℂ)) (𝓝 (1:ℂ)) :=
    hflip.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ s : ℂ in 𝓝[≠] (1:ℂ), s≠1 := self_mem_nhdsWithin
  have hgrel : ∀ᶠ s : ℂ in 𝓝[≠] (1:ℂ),
      g s=eps*w s*(-1:ℂ)^r*g (2-s) := by
    filter_upwards [hfac'.filter_mono nhdsWithin_le_nhds,hf.eventually hfac',
      heq.filter_mono nhdsWithin_le_nhds,hn] with s h1 h2 he hne
    have hs : (2-s-1:ℂ) = -(s-1) := by ring
    rw [h1,h2,hs,neg_eq_neg_one_mul,mul_pow] at he
    have hz : (s-1)^r≠0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
    apply mul_left_cancel₀ hz
    calc
      (s-1)^r*g s = eps*w s*((-1:ℂ)^r*(s-1)^r*g (2-s)) := he
      _ = (s-1)^r*(eps*w s*(-1:ℂ)^r*g (2-s)) := by ring
  have hgL : Tendsto g (𝓝[≠] (1:ℂ)) (𝓝 (g 1)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hwL : Tendsto w (𝓝[≠] (1:ℂ)) (𝓝 (w 1)) :=
    hw.tendsto.mono_left nhdsWithin_le_nhds
  have hgR := hg.continuousAt.tendsto.comp hf
  have hright : Tendsto (fun s : ℂ => eps*w s*(-1:ℂ)^r*g (2-s))
      (𝓝[≠] (1:ℂ)) (𝓝 (eps*w 1*(-1:ℂ)^r*g 1)) :=
    ((tendsto_const_nhds.mul hwL).mul tendsto_const_nhds).mul hgR
  have hgrelEq : g =ᶠ[𝓝[≠] (1:ℂ)] (fun s => eps*w s*(-1:ℂ)^r*g (2-s)) := hgrel
  have hlim := tendsto_nhds_unique hgL (hright.congr' hgrelEq.symm)
  rw [hw1,mul_one] at hlim
  apply mul_right_cancel₀ hg1
  simpa only [one_mul] using hlim.symm

/-- Historical root-plus-one consumer, for actual analytic rank. -/
theorem native_root_plus_even {E : WeierstrassCurve ℚ}
    (Lc : LFunctionContinued E) (w : ℂ → ℂ)
    (hw : ContinuousAt w 1) (hw1 : w 1=1)
    (heq : ∀ᶠ s in 𝓝 (1:ℂ),Lc.L s=w s*Lc.L (2-s)) :
    Even Lc.analyticRank.toNat := by
  have hf : Lc.analyticRank≠⊤ :=
    ATK.BSDContinuationBound.finite_order_of_continuation Lc.continuacao
  have h := reflection_order_sign (Lc.entire.analyticAt 1)
    (show analyticOrderAt Lc.L 1 = (Lc.analyticRank.toNat:ℕ∞) from (ENat.natCast_toNat hf).symm)
    hw hw1 (eps:=1) (by simpa using heq)
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  rw [ho.neg_one_pow] at h
  norm_num at h

theorem native_root_minus_odd {E : WeierstrassCurve ℚ}
    (Lc : LFunctionContinued E) (w : ℂ → ℂ)
    (hw : ContinuousAt w 1) (hw1 : w 1=1)
    (heq : ∀ᶠ s in 𝓝 (1:ℂ),Lc.L s=(-1:ℂ)*w s*Lc.L (2-s)) :
    Odd Lc.analyticRank.toNat := by
  have hf : Lc.analyticRank≠⊤ :=
    ATK.BSDContinuationBound.finite_order_of_continuation Lc.continuacao
  have h := reflection_order_sign (Lc.entire.analyticAt 1)
    (show analyticOrderAt Lc.L 1 = (Lc.analyticRank.toNat:ℕ∞) from (ENat.natCast_toNat hf).symm)
    hw hw1 heq
  by_contra hn
  have he := Nat.not_odd_iff_even.mp hn
  rw [he.neg_one_pow] at h
  norm_num at h

/-- Historical root-minus-one central vanishing consumer. No rank
equality or finite Sha hypothesis is used. -/
theorem native_root_minus_zero {E : WeierstrassCurve ℚ}
    (Lc : LFunctionContinued E) (w : ℂ → ℂ) (hw1 : w 1=1)
    (heq : ∀ᶠ s in 𝓝 (1:ℂ),Lc.L s=(-1:ℂ)*w s*Lc.L (2-s)) :
    Lc.L 1=0 := by
  have h := heq.self_of_nhds
  norm_num [hw1] at h
  linear_combination (1/2:ℂ) * h

set_option pp.fullNames true
#print axioms reflection_order_sign
#print axioms native_root_plus_even
#print axioms native_root_minus_odd
#print axioms native_root_minus_zero
end ATK.BSDNativeFunctionalParity539
