import ATK.XiAnalitica

/-!
# Native oriented multiplicity detector
The exact logarithmic derivative pole is retained, including the analytic
remainder. Both horizontal orientations recover the same multiplicity after
normalizing by their own direction. No attraction to the critical line is used.
-/
open Complex Filter Topology Set Metric
open scoped Real
namespace ATK.XiOrientedMultiplicity
open ATK.ClosedMath.Jensen (xiE xiE_zero_iff)
open ATK.XiAnalitica (analyticAt_xiE xiE_order_ne_top rh_iff_xiE_direita)

noncomputable def leftDetector (f : ℂ → ℂ) (z : ℂ) (e : ℝ) : ℝ :=
  -e * (logDeriv f (z - (e : ℂ))).re
noncomputable def rightDetector (f : ℂ → ℂ) (z : ℂ) (e : ℝ) : ℝ :=
  e * (logDeriv f (z + (e : ℂ))).re

/-- Recover the analytic remainder from the actual local factorization.
The eventual equality retains both its value and the nonzero locus. -/
theorem local_logDeriv_factor {f : ℂ → ℂ} {z₀ : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z₀) (hm : analyticOrderAt f z₀ = m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, z ≠ z₀ →
        logDeriv f z = (m : ℂ) / (z-z₀) + logDeriv g z ∧ f z ≠ 0 := by
  obtain ⟨g, hg, hg0, hev⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  refine ⟨g,hg,hg0,?_⟩
  have hall := hev.and (hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne hg0))
  obtain ⟨V,hVsub,hVo,hz₀V⟩ := _root_.eventually_nhds_iff.mp hall
  filter_upwards [hVo.mem_nhds hz₀V] with z hz
  intro hzz
  obtain ⟨_,hga,hgz⟩ := hVsub z hz
  have hfe : f =ᶠ[𝓝 z] fun w => (w-z₀)^m*g w := by
    filter_upwards [hVo.mem_nhds hz] with w hw
    rw [(hVsub w hw).1,smul_eq_mul]
  have hd := ATK.ClosedMath.logDeriv_ordem m hga.differentiableAt.hasDerivAt hzz hgz
  have hfz : f z = (z-z₀)^m*g z := by rw [(hVsub z hz).1,smul_eq_mul]
  have hzz' : z-z₀ ≠ 0 := sub_ne_zero.mpr hzz
  refine ⟨?_, by rw [hfz]; exact mul_ne_zero (pow_ne_zero _ hzz') hgz⟩
  rw [logDeriv_apply,hfe.deriv_eq,hd.deriv,hfz,logDeriv_apply]
  field_simp

theorem continuous_logDeriv_re {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hn : g z ≠ 0) :
    ContinuousAt (fun z => (logDeriv g z).re) z := by
  have h : ContinuousAt (fun z => deriv g z / g z) z :=
    hg.deriv.continuousAt.div hg.continuousAt hn
  exact Complex.continuous_re.continuousAt.comp h

theorem tendsto_leftDetector {f : ℂ → ℂ} {z : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z) (hm : analyticOrderAt f z = m) :
    Tendsto (leftDetector f z) (𝓝[>] (0 : ℝ)) (𝓝 (m : ℝ)) := by
  obtain ⟨g,hg,hg0,hfac⟩ := local_logDeriv_factor hf hm
  have hmov : Tendsto (fun e : ℝ => z - (e : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun e : ℝ => z - (e : ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hrem : Tendsto (fun e : ℝ => (logDeriv g (z-(e:ℂ))).re) (𝓝[>] 0) (𝓝 (logDeriv g z).re) :=
    (continuous_logDeriv_re hg hg0).tendsto.comp hmov
  have he0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun e : ℝ => (m:ℝ)-e*(logDeriv g (z-(e:ℂ))).re)
      (𝓝[>] 0) (𝓝 (m:ℝ)) := by
    simpa using (tendsto_const_nhds.sub (he0.mul hrem))
  refine hlim.congr' ?_
  filter_upwards [hmov.eventually hfac,self_mem_nhdsWithin] with e hl he
  have hp : 0 < e := he
  have hne : z-(e:ℂ) ≠ z := by
    intro h
    have : (e:ℂ) = 0 := by linear_combination -h
    exact hp.ne' (by exact_mod_cast this)
  have heq := (hl hne).1
  have hreal : ((m:ℂ)/(z-(e:ℂ)-z)).re = -(m:ℝ)/e := by
    rw [show z-(e:ℂ)-z = ((-e:ℝ):ℂ) by push_cast; ring]
    rw [show (m:ℂ) = ((m:ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_div,Complex.ofReal_re]
    ring
  rw [leftDetector,heq,Complex.add_re,hreal]
  field_simp [hp.ne']
  <;> ring

theorem tendsto_rightDetector {f : ℂ → ℂ} {z : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z) (hm : analyticOrderAt f z = m) :
    Tendsto (rightDetector f z) (𝓝[>] (0 : ℝ)) (𝓝 (m : ℝ)) := by
  obtain ⟨g,hg,hg0,hfac⟩ := local_logDeriv_factor hf hm
  have hmov : Tendsto (fun e : ℝ => z + (e : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun e : ℝ => z + (e : ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hrem : Tendsto (fun e : ℝ => (logDeriv g (z+(e:ℂ))).re) (𝓝[>] 0) (𝓝 (logDeriv g z).re) :=
    (continuous_logDeriv_re hg hg0).tendsto.comp hmov
  have he0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun e : ℝ => (m:ℝ)+e*(logDeriv g (z+(e:ℂ))).re)
      (𝓝[>] 0) (𝓝 (m:ℝ)) := by
    simpa using (tendsto_const_nhds.add (he0.mul hrem))
  refine hlim.congr' ?_
  filter_upwards [hmov.eventually hfac,self_mem_nhdsWithin] with e hl he
  have hp : 0 < e := he
  have hne : z+(e:ℂ) ≠ z := by
    intro h
    have : (e:ℂ) = 0 := by linear_combination h
    exact hp.ne' (by exact_mod_cast this)
  have heq := (hl hne).1
  have hreal : ((m:ℂ)/(z+(e:ℂ)-z)).re = (m:ℝ)/e := by
    rw [show z+(e:ℂ)-z = (e:ℂ) by ring]
    rw [show (m:ℂ) = ((m:ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_div,Complex.ofReal_re]
  rw [rightDetector,heq,Complex.add_re,hreal]
  field_simp [hp.ne']
  <;> ring

/-- Exact finite order of the native xi, recovered from either orientation. -/
theorem xi_oriented_detector (z : ℂ) :
    ∃ m : ℕ, analyticOrderAt xiE z = m ∧
      Tendsto (leftDetector xiE z) (𝓝[>] (0:ℝ)) (𝓝 (m:ℝ)) ∧
      Tendsto (rightDetector xiE z) (𝓝[>] (0:ℝ)) (𝓝 (m:ℝ)) ∧
      (m=0 ↔ xiE z ≠ 0) := by
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (xiE_order_ne_top z)
  refine ⟨m,hm.symm,tendsto_leftDetector (analyticAt_xiE z) hm.symm,
    tendsto_rightDetector (analyticAt_xiE z) hm.symm,?_⟩
  constructor
  · intro h hz
    have hn := (analyticAt_xiE z).analyticOrderAt_ne_zero.mpr hz
    apply hn
    rw [← hm,h]; rfl
  · intro hz
    by_contra hn
    apply hz
    apply (analyticAt_xiE z).analyticOrderAt_ne_zero.mp
    rw [← hm]
    exact_mod_cast hn

/-- Kernel-level alternative to the sign criterion: exact asymptotic
annihilation of the oriented detector at every point, with no imposed attractor. -/
theorem xi_regular_iff_leftDetector_zero (z : ℂ) :
    xiE z ≠ 0 ↔ Tendsto (leftDetector xiE z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨m,hm,hl,hr,he⟩ := xi_oriented_detector z
  constructor
  · intro h
    have hz := he.mpr h
    simpa [hz] using hl
  · intro h
    have hn : (m:ℝ) = 0 := tendsto_nhds_unique hl h
    exact he.mp (by exact_mod_cast hn)

/-- A zero forces a quantitative lower bound for the negative pressure. -/
noncomputable def negativePressure (f : ℂ → ℂ) (s : ℂ) : ℝ :=
  max (-(logDeriv f s).re) 0

theorem negativePressure_local_lower {z : ℂ} {m : ℕ}
    (hm : analyticOrderAt xiE z = m) (hmpos : 0 < m) :
    ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ),
       (m:ℝ)/(2*e) ≤ negativePressure xiE (z-(e:ℂ)) := by
  have ht := tendsto_leftDetector (analyticAt_xiE z) hm
  have hpos : (0:ℝ) < m := by exact_mod_cast hmpos
  have hhalf : (m:ℝ)/2 < (m:ℝ) := by linarith
  filter_upwards [ht.eventually (Ioi_mem_nhds hhalf),self_mem_nhdsWithin] with e hv he
  have hp : 0<e := he
  unfold leftDetector at hv
  have hl : (m:ℝ)/(2*e) ≤ -(logDeriv xiE (z-(e:ℂ))).re := by
    apply (div_le_iff₀ (by positivity : 0 < 2*e)).2
    linarith
  exact hl.trans (le_max_left _ _)

theorem rh_iff_leftDetector_zero :
    RiemannHypothesis ↔ ∀ z : ℂ, 1/2 < z.re →
      Tendsto (leftDetector xiE z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [rh_iff_xiE_direita]
  exact forall_congr' fun z => forall_congr' fun _ => xi_regular_iff_leftDetector_zero z

open ATK.ClosedMath.Terminal (Kn Splus Kn_sub cobertura)

/-- Each finite search region is strictly inside every larger region; even
zeros on previous boundaries are retained as interior candidates. -/
theorem Kn_strict_margin {n k : ℕ} (hn : 5≤n) (hnk : n<k) {z : ℂ}
    (hz : z ∈ Kn n) :
    1/2+1/(k:ℝ)<z.re ∧ z.re<1-1/(k:ℝ) ∧ |z.im|<(k:ℝ) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hkr : (n:ℝ)<k := by exact_mod_cast hnk
  have hrec : 1/(k:ℝ)<1/(n:ℝ) := one_div_lt_one_div_of_lt hnr hkr
  exact ⟨by linarith [hz.1], by linarith [hz.2.1], lt_of_le_of_lt hz.2.2 hkr⟩

theorem Kn_nested {n k : ℕ} (hn : 5≤n) (hnk : n≤k) : Kn n ⊆ Kn k := by
  rcases hnk.eq_or_lt with rfl | hlt
  · exact Set.Subset.rfl
  · intro z hz
    obtain ⟨h1,h2,h3⟩ := Kn_strict_margin hn hlt hz
    exact ⟨h1.le,h2.le,h3.le⟩

theorem rh_iff_all_Kn_detectors_zero :
    RiemannHypothesis ↔ ∀ n : ℕ, 5≤n → ∀ z∈Kn n,
      Tendsto (leftDetector xiE z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  constructor
  · intro h n hn z hz
    exact (rh_iff_leftDetector_zero.mp h) z (Kn_sub hn hz).1
  · intro h
    apply rh_iff_xiE_direita.mpr
    intro z hright hz
    have hzstrip := (xiE_zero_iff z).mp hz
    have hs : z ∈ Splus := ⟨hright,hzstrip.2.2⟩
    rw [cobertura] at hs
    simp only [Set.mem_iUnion,Set.mem_setOf_eq,exists_prop] at hs
    obtain ⟨n,hn,hzn⟩ := hs
    exact (xi_regular_iff_leftDetector_zero z).mpr (h n hn z hzn) hz

#print axioms local_logDeriv_factor
#print axioms continuous_logDeriv_re
#print axioms tendsto_leftDetector
#print axioms tendsto_rightDetector
#print axioms xi_oriented_detector
#print axioms xi_regular_iff_leftDetector_zero
#print axioms negativePressure_local_lower
#print axioms rh_iff_leftDetector_zero
#print axioms Kn_strict_margin
#print axioms Kn_nested
#print axioms rh_iff_all_Kn_detectors_zero
end ATK.XiOrientedMultiplicity
