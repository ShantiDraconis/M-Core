import ATK.NSSpectralEnergyWindow
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Real Set Filter Topology
open scoped ContDiff SchwartzMap InnerProductSpace Interval
open ATK.LigacaoNS (E3 div modeloNS)
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos ATK.NSEquacao
open ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia (Q Q_nonneg integrable_Q)
open ATK.NSEnergySafeEntry
open ATK.Conditional.NavierStokes
namespace ATK.NSSpectralEnergyWindow

/-- This exact variance defect records the radial spread of genuine
Fourier energy. It is not discarded in the energy-window budget. -/
noncomputable def energyRadialVariance (f : E3 → C3) : ℝ :=
  Q 0 f * Q 1 f - (momentPower 1 f)^2

theorem energyRadialVariance_nonneg {f : E3→C3} (hf : Continuous f) {C:ℝ} (h4 : Cota 4 C f) :
    0≤energyRadialVariance f := sub_nonneg.mpr (angular_energy_interpolation hf h4)

/-- Exact variance integral, with its normalization, on the true positive
energy branch. -/
theorem energyRadialVariance_identity {f : E3→C3} (hf : Continuous f)
    {C3' C4' : ℝ} (h3 : Cota 3 C3' f) (h4 : Cota 4 C4' f)
    (hA : 0<Q 0 f) :
    energyRadialVariance f = Q 0 f *
      (∫ ξ : E3, (‖ξ‖-momentPower 1 f / Q 0 f)^2*‖f ξ‖^2) := by
  let A := Q 0 f
  let X := momentPower 1 f
  let E := Q 1 f
  let a := X/A
  let g := fun ξ : E3 => (‖ξ‖-a)^2*‖f ξ‖^2
  have hI0 := integrable_Q (k:=0) (m:=4) (by decide) hf h4
  have hI1 := momentPower_integrable hf 1 h3
  have hI2 := integrable_Q (k:=1) (m:=4) (by decide) hf h4
  have hge : g = fun ξ : E3 => (‖ξ‖^(2*1)*‖f ξ‖^2 -
      (2*a)*(‖ξ‖^1*‖f ξ‖^2)) + a^2*(‖ξ‖^(2*0)*‖f ξ‖^2) := by
    funext ξ
    unfold g
    ring
  have hval : (∫ ξ,g ξ) = E-2*a*X+a^2*A := by
    have hi := integral_add (hI2.sub (hI1.const_mul (2*a))) (hI0.const_mul (a^2))
    change (∫ ξ : E3,(‖ξ‖^(2*1)*‖f ξ‖^2 - 2*a*(‖ξ‖^1*‖f ξ‖^2)) +
        a^2*(‖ξ‖^(2*0)*‖f ξ‖^2)) =
        (∫ ξ : E3, ‖ξ‖^(2*1)*‖f ξ‖^2 - 2*a*(‖ξ‖^1*‖f ξ‖^2)) +
        (∫ ξ : E3,a^2*(‖ξ‖^(2*0)*‖f ξ‖^2)) at hi
    rw [integral_sub hI2 (hI1.const_mul (2*a)),integral_const_mul,integral_const_mul] at hi
    rw [hge]
    exact hi
  unfold energyRadialVariance
  change A*E-X^2=A*(∫ ξ,g ξ)
  rw [hval]
  dsimp [a]
  field_simp [ne_of_gt (show 0<A from hA)] <;> ring

/-- For a genuine nonzero continuous density, the exact defect is strictly
positive: such a density cannot be supported on a single sphere. -/
theorem energyRadialVariance_pos {f : E3→C3} (hf : Continuous f)
    {C3' C4' : ℝ} (h3 : Cota 3 C3' f) (h4 : Cota 4 C4' f)
    (hA : 0<Q 0 f) : 0<energyRadialVariance f := by
  let a := momentPower 1 f / Q 0 f
  let g := fun ξ : E3 => (‖ξ‖-a)^2*‖f ξ‖^2
  have hgc : Continuous g := by unfold g; fun_prop
  have hgn : ∀ ξ, 0≤g ξ := fun ξ => by unfold g; positivity
  have hI0 := integrable_Q (k:=0) (m:=4) (by decide) hf h4
  have hI1 := momentPower_integrable hf 1 h3
  have hI2 := integrable_Q (k:=1) (m:=4) (by decide) hf h4
  have hge : g = fun ξ : E3 => (‖ξ‖^(2*1)*‖f ξ‖^2 -
      (2*a)*(‖ξ‖^1*‖f ξ‖^2)) + a^2*(‖ξ‖^(2*0)*‖f ξ‖^2) := by
    funext ξ
    unfold g
    ring
  have hint : Integrable g := by
    rw [hge]
    exact (hI2.sub (hI1.const_mul (2*a))).add (hI0.const_mul (a^2))
  by_contra! hn
  have hv : energyRadialVariance f=0 := le_antisymm hn (energyRadialVariance_nonneg hf h4)
  have hv' := energyRadialVariance_identity hf h3 h4 hA
  change energyRadialVariance f = Q 0 f*(∫ ξ,g ξ) at hv'
  rw [hv] at hv'
  have hzero : (∫ ξ,g ξ)=0 := (mul_eq_zero.mp hv'.symm).resolve_left hA.ne'
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hgn) hint).mp hzero
  have heq : g=fun _=>0 := (Continuous.ae_eq_iff_eq volume hgc continuous_const).mp hae
  have hex : ∃ x : E3, f x≠0 := by
    by_contra! h
    unfold Q at hA
    simp [h] at hA
  obtain ⟨x,hx⟩ := hex
  have hopen : IsOpen {y:E3 | f y≠0} := isOpen_ne.preimage hf
  have hr (y:E3) (hy:f y≠0) : ‖y‖=a := by
    have hz : g y=0 := congrFun heq y
    unfold g at hz
    by_contra hn
    exact (ne_of_gt (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (sq_pos_of_pos (norm_pos_iff.mpr hy)))) hz
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen x hx
  -- A nonzero point exists in the open support even when x is the origin.
  have hex' : ∃ y : E3, f y≠0 ∧ 0<‖y‖ := by
    by_cases hnx : x=0
    · let y : E3 := (δ/2:ℝ) • ATK.LigacaoNS.e (0:Fin 3)
      have hy : ‖y‖=δ/2 := by
        unfold y
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
        simp [ATK.LigacaoNS.e]
      have hb : y∈Metric.ball x δ := by
        rw [hnx,Metric.mem_ball,dist_zero_right,hy]; linarith
      exact ⟨y,hball hb,by rw [hy];positivity⟩
    · exact ⟨x,hx,norm_pos_iff.mpr hnx⟩
  obtain ⟨y,hy,hny⟩ := hex'
  obtain ⟨ε,hε,hball'⟩ := Metric.isOpen_iff.mp hopen y hy
  let k := 1+ε/(2*‖y‖)
  let z := k • y
  have hk : 0<k := by dsimp [k];positivity
  have hd : dist z y=ε/2 := by
    rw [dist_eq_norm]
    change ‖k • y-y‖=_
    have he : k • y-y=(k-1) • y := by rw [sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by dsimp [k]; linarith [div_nonneg hε.le (show 0≤2*‖y‖ by positivity)])]
    dsimp [k]
    field_simp [hny.ne'] <;> ring
  have hz : f z≠0 := hball' (Metric.mem_ball.mpr (by rw [hd];linarith))
  have hzn : ‖z‖=‖y‖+ε/2 := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    dsimp [k]
    field_simp [hny.ne'] <;> ring
  linarith [hr y hy, hr z hz]

theorem energyRadialVariance_continuousOn {c T : ℝ} {v : E3×ℝ→C3} (h : SolF c T v) :
    ContinuousOn (fun t => energyRadialVariance (fun ξ => v (ξ,t))) (Icc 0 T) := by
  have hx : ContinuousOn (fun t => momentPower 1 (fun ξ => v (ξ,t))) (Icc 0 T) :=
    fun t ht => (hasDerivWithinAt_momentPower h 1 ht).continuousWithinAt
  exact ((continuousOn_Q h 0).mul (continuousOn_Q h 1)).sub (hx.pow 2)

/-- The full exact phase budget: kinetic energy squared decreases by
the critical integral plus a positive radial variance integral. -/
theorem energy_variance_window_identity {c T : ℝ} {v : E3×ℝ→C3} (h : SolF c T v)
    {s t:ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    (Q 0 (fun ξ => v (ξ,s)))^2-(Q 0 (fun ξ => v (ξ,t)))^2 =
      4*c*((∫ r in s..t, (momentPower 1 (fun ξ => v (ξ,r)))^2)+
        ∫ r in s..t, energyRadialVariance (fun ξ => v (ξ,r))) := by
  let A := fun r : ℝ => Q 0 (fun ξ => v (ξ,r))
  let E := fun r : ℝ => Q 1 (fun ξ => v (ξ,r))
  let X := fun r : ℝ => momentPower 1 (fun ξ => v (ξ,r))
  let F := fun r : ℝ => A r^2
  let B := fun r : ℝ => A r*E r
  let V := fun r : ℝ => energyRadialVariance (fun ξ => v (ξ,r))
  have hsub : Icc s t ⊆ Icc 0 T := fun r hr => ⟨hs.trans hr.1,hr.2.trans ht⟩
  have hF : ContinuousOn F (Icc s t) := ((continuousOn_Q h 0).pow 2).mono hsub
  have hBc : ContinuousOn B (Icc s t) := ((continuousOn_Q h 0).mul (continuousOn_Q h 1)).mono hsub
  have hBi : IntervalIntegrable B volume s t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hst]
  have hder : ∀ r ∈ Ioo s t, HasDerivWithinAt F (-(4*c)*B r) (Ioi r) r := by
    intro r hr
    have hr' : r∈Icc 0 T := hsub (Ioo_subset_Icc_self hr)
    have hN : Icc (0:ℝ) T ∈ 𝓝 r := by
      apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds
        (show r∈Ioo 0 T from ⟨hs.trans_lt hr.1,hr.2.trans_le ht⟩))
      exact Ioo_subset_Icc_self
    have hp := ((energy_derivative_exact h hr').pow 2).hasDerivAt hN
    convert hp.hasDerivWithinAt using 1
    dsimp [A,E,B]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hF hder
    (hBi.const_mul (-(4*c)))
  rw [intervalIntegral.integral_const_mul] at hi
  have hXi : IntervalIntegrable (fun r=> X r^2) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact (show ContinuousOn X (Icc 0 T) from
      fun r hr => (hasDerivWithinAt_momentPower h 1 hr).continuousWithinAt).pow 2 |>.mono hsub
  have hVi : IntervalIntegrable V volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact (energyRadialVariance_continuousOn h).mono hsub
  have hsplit : (∫ r in s..t,B r)=(∫ r in s..t,X r^2)+(∫ r in s..t,V r) := by
    rw [←intervalIntegral.integral_add hXi hVi]
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp [B,A,E,X,V,energyRadialVariance]
    ring
  rw [hsplit] at hi
  change F s-F t = 4*c*((∫ r in s..t,X r^2)+ ∫ r in s..t,V r)
  linarith only [hi]

/-- The actual time-integrated radial spread is nonnegative, and is
strictly positive whenever an attained interval contains positive mass. -/
theorem energy_variance_integral_nonneg {c T : ℝ} {v : E3×ℝ→C3} (h : SolF c T v)
    {s t:ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    0 ≤ ∫ r in s..t, energyRadialVariance (fun ξ => v (ξ,r)) := by
  obtain ⟨C,hC⟩ := h.pesos 4
  exact intervalIntegral.integral_nonneg hst fun r hr =>
    energyRadialVariance_nonneg (h.cont_slice ⟨hs.trans hr.1,hr.2.trans ht⟩)
      (hC r ⟨hs.trans hr.1,hr.2.trans ht⟩)

theorem energy_variance_integral_pos {c T : ℝ} {v : E3×ℝ→C3} (h : SolF c T v)
    {s t:ℝ} (hs : 0≤s) (hst : s<t) (ht : t≤T)
    (hA : 0<Q 0 (fun ξ => v (ξ,s))) :
    0 < ∫ r in s..t, energyRadialVariance (fun ξ => v (ξ,r)) := by
  obtain ⟨C3',h3⟩ := h.pesos 3
  obtain ⟨C4',h4⟩ := h.pesos 4
  have hsub : Icc s t ⊆ Icc 0 T := fun r hr => ⟨hs.trans hr.1,hr.2.trans ht⟩
  apply intervalIntegral.integral_pos hst ((energyRadialVariance_continuousOn h).mono hsub)
  · intro r hr
    have hr' := hsub (Ioc_subset_Icc_self hr)
    exact energyRadialVariance_nonneg (h.cont_slice hr') (h4 r hr')
  · have hs' := hsub (show s∈Icc s t from ⟨le_rfl,hst.le⟩)
    exact ⟨s,⟨le_rfl,hst.le⟩,energyRadialVariance_pos (h.cont_slice hs') (h3 s hs') (h4 s hs') hA⟩

/-- Intrinsic producer: an admissible augmented window directly attains a
strict critical entry, with no existence/regularity target as a premise. -/
theorem entry_of_angular_variance_window {c T : ℝ} {v : E3×ℝ→C3} (h : SolF c T v)
    {s t:ℝ} (hs : 0≤s) (hst : s<t) (ht : t<T)
    (hwindow : (Q 0 (fun ξ => v (ξ,s)))^2 ≤
      (Q 0 (fun ξ => v (ξ,t)))^2 +
      4*c*((angularCap c)^2*(t-s) +
        ∫ r in s..t, energyRadialVariance (fun ξ => v (ξ,r)))) :
    ∃ q∈Ico 0 T, momentPower 1 (fun ξ => v (ξ,q)) < angularCap c := by
  by_contra! hn
  let X := fun r : ℝ => momentPower 1 (fun ξ => v (ξ,r))
  have hsub : Icc s t ⊆ Icc 0 T := fun r hr => ⟨hs.trans hr.1,hr.2.trans ht.le⟩
  have hxc : ContinuousOn (fun r=> X r^2) (Icc s t) :=
    (show ContinuousOn X (Icc 0 T) from
      fun r hr => (hasDerivWithinAt_momentPower h 1 hr).continuousWithinAt).pow 2 |>.mono hsub
  have hlt : ∀ r∈Icc s t, (angularCap c)^2<X r^2 := by
    intro r hr
    have hr' : r∈Ico 0 T := ⟨hs.trans hr.1,hr.2.trans_lt ht⟩
    have hcap : angularCap c<X r := by
      by_contra! hh
      obtain ⟨q,hq,hqcap⟩ := angular_closed_slice_attains_entry h hr' hh
      exact not_lt_of_ge (hn q hq) hqcap
    exact pow_lt_pow_left₀ hcap (angularCap_pos h.hc).le (by decide:(2:ℕ)≠0)
  have hp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hst
    (g:=fun r=> X r^2) continuousOn_const hxc
    (fun r hr=> (hlt r ⟨hr.1.le,hr.2⟩).le) ⟨s,⟨le_rfl,hst.le⟩,hlt s ⟨le_rfl,hst.le⟩⟩
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hp
  have hi := energy_variance_window_identity h hs hst.le ht.le
  change _-_=4*c*((∫ r in s..t,X r^2)+_) at hi
  nlinarith only [hi,hwindow,mul_lt_mul_of_pos_left hp (show 0<4*c by positivity [h.hc])]

/-- Feed the intrinsic augmented window into the existing O3 consumer. -/
theorem O3_of_angular_variance_window (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3×ℝ→C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3×ℝ, ip p.1 (v p)=0) (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    {s t:ℝ} (hs : 0≤s) (hst : s<t) (ht : t<T)
    (hwindow : (Q 0 (fun ξ => v (ξ,s)))^2 ≤
      (Q 0 (fun ξ => v (ξ,t)))^2 +
      4*(4*π^2*ν)*((angularCap (4*π^2*ν))^2*(t-s) +
        ∫ r in s..t, energyRadialVariance (fun ξ => v (ξ,r)))) :
    ∃ B, ∀ T', modeloNS.SmoothOn (ν,(S:E3→E3)) T' →
      ∀ t ∈ Ico 0 T', modeloNS.enstrophy (ν,(S:E3→E3)) t ≤ B := by
  obtain ⟨q,hq,hcap⟩ := entry_of_angular_variance_window (solF_of_sol hν hT hv hd hh)
    hs hst ht hwindow
  exact O3_of_angular_slice ν hν S hdiv hT hv hd hh hq hcap

/-- For hypothetical failure the old strict energy budget has the new,
exact strictly positive spread term, not a guessed multiplier. -/
theorem failure_angular_variance_budget (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3×ℝ→C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3×ℝ, ip p.1 (v p)=0) (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    (hfail : ¬ modeloNS.GlobalSmooth (ν,(S:E3→E3))) {s t:ℝ}
    (hs : 0≤s) (hst : s<t) (ht : t<T) :
    (Q 0 (fun ξ => v (ξ,t)))^2 +
      4*(4*π^2*ν)*((angularCap (4*π^2*ν))^2*(t-s) +
        ∫ r in s..t, energyRadialVariance (fun ξ => v (ξ,r))) <
      (Q 0 (fun ξ => v (ξ,s)))^2 := by
  let c := 4*π^2*ν
  let h := solF_of_sol hν hT hv hd hh
  have hc : 0<c := by positivity
  let X := fun r : ℝ => momentPower 1 (fun ξ => v (ξ,r))
  have hsub : Icc s t ⊆ Icc 0 T := fun r hr => ⟨hs.trans hr.1,hr.2.trans ht.le⟩
  have hxc : ContinuousOn (fun r=> X r^2) (Icc s t) :=
    (show ContinuousOn X (Icc 0 T) from
      fun r hr => (hasDerivWithinAt_momentPower h 1 hr).continuousWithinAt).pow 2 |>.mono hsub
  have hlt : ∀ r∈Icc s t, (angularCap c)^2<X r^2 := by
    intro r hr
    have hcap := failure_strictly_above_angular_cap ν hν S hdiv hT hv hd hh hfail
      (show r∈Ico 0 T from ⟨hs.trans hr.1,hr.2.trans_lt ht⟩)
    exact pow_lt_pow_left₀ hcap (angularCap_pos hc).le (by decide:(2:ℕ)≠0)
  have hp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hst
    (g:=fun r=> X r^2) continuousOn_const hxc
    (fun r hr=> (hlt r ⟨hr.1.le,hr.2⟩).le) ⟨s,⟨le_rfl,hst.le⟩,hlt s ⟨le_rfl,hst.le⟩⟩
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hp
  have hi := energy_variance_window_identity h hs hst.le ht.le
  change _-_=4*c*((∫ r in s..t,X r^2)+_) at hi
  change _+4*c*((angularCap c)^2*(t-s)+_)<_
  nlinarith only [hi,mul_lt_mul_of_pos_left hp (show 0<4*c by positivity)]

/-- Positive-length variance-aware budget gives global regularity by
the same original B3/O3 chain, with no appeal to a presumed global solution. -/
theorem global_of_angular_variance_window (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3×ℝ→C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3×ℝ, ip p.1 (v p)=0) (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    {s t:ℝ} (hs : 0≤s) (hst : s<t) (ht : t<T)
    (hwindow : (Q 0 (fun ξ => v (ξ,s)))^2 ≤
      (Q 0 (fun ξ => v (ξ,t)))^2 +
      4*(4*π^2*ν)*((angularCap (4*π^2*ν))^2*(t-s) +
        ∫ r in s..t, energyRadialVariance (fun ξ => v (ξ,r)))) :
    modeloNS.GlobalSmooth (ν,(S:E3→E3)) := by
  by_contra hn
  exact not_lt_of_ge hwindow (failure_angular_variance_budget ν hν S hdiv hT hv hd hh hn hs hst ht)

end ATK.NSSpectralEnergyWindow
#print axioms ATK.NSSpectralEnergyWindow.energyRadialVariance
#print axioms ATK.NSSpectralEnergyWindow.energyRadialVariance_nonneg
#print axioms ATK.NSSpectralEnergyWindow.energyRadialVariance_identity
#print axioms ATK.NSSpectralEnergyWindow.energyRadialVariance_pos
#print axioms ATK.NSSpectralEnergyWindow.energyRadialVariance_continuousOn
#print axioms ATK.NSSpectralEnergyWindow.energy_variance_window_identity
#print axioms ATK.NSSpectralEnergyWindow.failure_angular_variance_budget
#print axioms ATK.NSSpectralEnergyWindow.global_of_angular_variance_window

#print axioms ATK.NSSpectralEnergyWindow.energy_variance_integral_nonneg
#print axioms ATK.NSSpectralEnergyWindow.energy_variance_integral_pos
#print axioms ATK.NSSpectralEnergyWindow.entry_of_angular_variance_window
#print axioms ATK.NSSpectralEnergyWindow.O3_of_angular_variance_window
