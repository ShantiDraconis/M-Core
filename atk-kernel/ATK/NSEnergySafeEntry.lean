import ATK.NSScaledSmallDataO3

open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia
namespace ATK.NSEnergySafeEntry

/-- Full energy identity, not merely monotonicity. -/
theorem energy_derivative_exact {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => Q 0 (fun ξ => v (ξ,s)))
      (-(2*c)*Q 1 (fun ξ => v (ξ,t))) (Icc 0 T) t := by
  have hd := hasDerivWithinAt_Q h 0 ht
  rw [deriv_Q_eq h 0 ht] at hd
  have hz : ∫ ξ, ‖ξ‖ ^ (2 * 0) * (inner ℂ (v (ξ, t)) (Bil v v (ξ, t))).re = 0 := by
    have e : (fun ξ => ‖ξ‖ ^ (2 * 0) * (inner ℂ (v (ξ, t)) (Bil v v (ξ, t))).re) =
        fun ξ => RCLike.re (inner ℂ (v (ξ, t)) (Bq (fun η => v (η, t)) ξ)) := by
      funext ξ
      simp [Bil_eq_Bq]
    have hint : Integrable fun ξ => inner ℂ (v (ξ, t)) (Bq (fun η => v (η, t)) ξ) := by
      obtain ⟨C0, hC0⟩ := h.pesos 0
      obtain ⟨Cb, hCb⟩ := (Suave.reg0 (h.suave_Bil 0)).2 4
      have hc1 := h.cont_slice ht
      have hc2 : Continuous fun ξ => Bil v v (ξ, t) := (Suave.reg0 (h.suave_Bil 0)).1 t ht
      refine ((integrable_inv_pow (le_refl 4)).const_mul (C0 * Cb)).mono'
        (hc1.inner hc2).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      have e1 := (hC0 t ht).le ξ
      have e2 := (hCb t ht).le_inv ξ
      have hC00 := (hC0 t ht).nonneg
      calc ‖inner ℂ (v (ξ, t)) (Bq (fun η => v (η, t)) ξ)‖
          ≤ ‖v (ξ, t)‖ * ‖Bil v v (ξ, t)‖ := norm_inner_le_norm _ _
        _ ≤ C0 * (Cb * ((1 + ‖ξ‖) ^ 4)⁻¹) := by gcongr
        _ = C0 * Cb * ((1 + ‖ξ‖) ^ 4)⁻¹ := by ring
    rw [e, integral_re hint, integral_inner_Bq (h.cont_slice ht) (h.pesos_slice ht)
      (fun ξ => h.div (ξ, t)) (fun ξ => h.herm ξ t)]
    simp
  rw [hz] at hd
  simpa using hd

noncomputable def κ (c : ℝ) : ℝ := c^2/((337/12:ℝ)*π^2*(I₁+1))

theorem κ_pos {c : ℝ} (hc : 0 < c) : 0 < κ c := by
  unfold κ
  positivity [I₁_nonneg]

noncomputable def safeTime (c A : ℝ) : ℝ := A^2/(4*c*(κ c)^2)

/-- Historical certified threshold and time, retained as exact comparison
objects; the active safe-time producer uses the sharper Fourier constant. -/
noncomputable def κLegacy (c : ℝ) : ℝ := c^2/(32*π^2*(I₁+1))
noncomputable def safeTimeLegacy (c A : ℝ) : ℝ := A^2/(4*c*(κLegacy c)^2)

theorem κ_sharp_ratio (c : ℝ) (hc : 0 < c) :
    κ c = (384/337 : ℝ) * κLegacy c := by
  unfold κ κLegacy
  field_simp [Real.pi_ne_zero, show I₁+1 ≠ 0 by positivity [I₁_nonneg]]
  <;> ring

theorem safeTime_sharp_ratio (c A : ℝ) (hc : 0 < c) :
    safeTime c A = (337/384 : ℝ)^2 * safeTimeLegacy c A := by
  unfold safeTime safeTimeLegacy
  rw [κ_sharp_ratio c hc]
  have hK : κLegacy c ≠ 0 := by unfold κLegacy; positivity [I₁_nonneg]
  field_simp [hc.ne',hK] <;> ring

theorem safeTime_nonneg {c A : ℝ} (hc : 0 < c) : 0 ≤ safeTime c A := by
  unfold safeTime
  positivity

/-- If the local solution reaches the explicit safe time, some point has
strictly subcritical energy–enstrophy product. No assumption about existence
up to that time is made in this theorem. -/
theorem entry_before_safeTime {c T : ℝ} {v : E3 × ℝ → C3} (h : SolF c T v)
    (htime : safeTime c (Q 0 (fun ξ => v (ξ,0))) ≤ T) :
    ∃ t ∈ Icc 0 (safeTime c (Q 0 (fun ξ => v (ξ,0)))),
      Q 0 (fun ξ => v (ξ,t)) * Q 1 (fun ξ => v (ξ,t)) < (κ c)^2 := by
  let a := fun t => Q 0 (fun ξ => v (ξ,t))
  let b := fun t => Q 1 (fun ξ => v (ξ,t))
  let τ := safeTime c (a 0)
  have hc := h.hc
  have hκ := κ_pos hc
  have hτ : 0 ≤ τ := safeTime_nonneg hc
  change ∃ t ∈ Icc 0 τ, a t*b t < (κ c)^2
  by_contra! hn
  let f := fun t => a t ^ 2 + 4*c*(κ c)^2*t
  let f' := fun t => -(4*c)*(a t*b t) + 4*c*(κ c)^2
  have hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (f' t) (Icc 0 τ) t := by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans htime⟩
    have h1 := (energy_derivative_exact h ht').pow 2
    have h2 : HasDerivWithinAt (fun s : ℝ => 4*c*(κ c)^2*s)
        (4*c*(κ c)^2) (Icc 0 T) t := by
      simpa using ((hasDerivAt_id t).const_mul (4*c*(κ c)^2)).hasDerivWithinAt
    have h3 := (h1.add h2).mono (Icc_subset_Icc_right htime)
    convert h3 using 1
    simp only [f',a,b]
    ring
  have hn' : ∀ t ∈ Icc 0 τ, f' t ≤ 0 := by
    intro t ht
    have hm := mul_le_mul_of_nonneg_left (hn t ht) (by positivity : 0 ≤ 4*c)
    dsimp [f']
    linarith
  have anti := antitoneOn_of_deriv hd hn'
  have hbound := anti ⟨le_rfl,hτ⟩ ⟨hτ,le_rfl⟩ hτ
  have he : 4*c*(κ c)^2*τ = a 0 ^ 2 := by
    dsimp [τ,safeTime]
    field_simp
  have hzero : a τ = 0 := by
    dsimp [f] at hbound
    rw [he] at hbound
    nlinarith [sq_nonneg (a τ)]
  have hprod := hn τ ⟨hτ,le_rfl⟩
  rw [hzero,zero_mul] at hprod
  exact (not_le.mpr (sq_pos_of_pos hκ)) hprod

/-- Barrier on a shifted time interval, starting from any subcritical slice. -/
theorem barrier_after {c T A E r : ℝ} {v : E3 × ℝ → C3} (h : SolF c T v)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hA : 0 < A) (hE : 0 < E) (hr : 0 < r)
    (hscale : A ≤ r^2*E)
    (hsmall : (337/12:ℝ)*π^2*(I₁+1)*r*E < c^2)
    (hQ0 : Q 0 (fun ξ => v (ξ,t₀)) ≤ A)
    (hQ1 : Q 1 (fun ξ => v (ξ,t₀)) ≤ E) :
    ∀ t ∈ Icc t₀ T, Q 1 (fun ξ => v (ξ,t)) ≤ E := by
  let y := fun t => Q 1 (fun ξ => v (ξ,t))
  let y' := fun t => ∫ ξ, ‖ξ‖ ^ (2 * 1) * (2 * inner ℝ (v (ξ,t)) (dv c v (ξ,t)))
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀.1
  have hc : ContinuousOn y (Icc t₀ T) := (continuousOn_Q h 1).mono hsub
  have hd : ∀ t ∈ Ico t₀ T, HasDerivWithinAt y (y' t) (Ici t) t := by
    intro t ht
    have ht' : t ∈ Ico 0 T := ⟨ht₀.1.trans ht.1,ht.2⟩
    have hlocal : Icc (0:ℝ) T ∈ 𝓝[Ici t] t := by
      refine mem_nhdsWithin.mpr ⟨Iio T,isOpen_Iio,ht.2,?_⟩
      intro s hs
      exact ⟨ht'.1.trans hs.2,hs.1.le⟩
    exact (hasDerivWithinAt_Q h 1 (Ico_subset_Icc_self ht')).mono_of_mem_nhdsWithin hlocal
  have hanti : AntitoneOn (fun t => Q 0 (fun ξ => v (ξ,t))) (Icc 0 T) :=
    antitoneOn_of_deriv (fun t ht => energy_derivative_exact h ht) (fun t _ => by
      have h1 := mul_nonneg h.hc.le (Q_nonneg 1 (fun ξ => v (ξ,t)))
      linarith)
  have hb : ∀ t ∈ Ico t₀ T, y t = E → y' t < 0 := by
    intro t ht heq
    have ht' : t ∈ Icc 0 T := ⟨ht₀.1.trans ht.1,ht.2.le⟩
    exact ATK.NSEnstrThreshold.derivative_negative_at_boundary_sharp h ht'
      hE hA hr hscale hsmall ((hanti ht₀ ht' ht.1).trans hQ0) heq
  exact fun t ht => image_le_of_deriv_right_lt_deriv_boundary hc hd hQ1
    (B := fun _ => E) (B' := fun _ => 0) (fun t => hasDerivAt_const t E)
    (fun t ht heq => hb t ht heq) ht

/-- Any strictly subcritical slice admits positive bounds A,E and a
valid length-scale r (without requiring it to be a new Schwartz datum). -/
theorem entry_parameters {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hprod : a*b < (κ c)^2) :
    ∃ A E r : ℝ, 0 < A ∧ 0 < E ∧ 0 < r ∧ a ≤ A ∧ b ≤ E ∧
      A ≤ r^2*E ∧ (337/12:ℝ)*π^2*(I₁+1)*r*E < c^2 := by
  have hκ := κ_pos hc
  have hC : 0 < (337/12:ℝ)*π^2*(I₁+1) := by positivity [I₁_nonneg]
  have hroot : sqrt (a*b) < κ c := by
    have hh := sqrt_lt_sqrt (mul_nonneg ha hb) hprod
    rwa [sqrt_sq hκ.le] at hh
  have hsmall : (337/12:ℝ)*π^2*(I₁+1)*sqrt (a*b) < c^2 := by
    have hmul := mul_lt_mul_of_pos_left hroot hC
    have he : (337/12:ℝ)*π^2*(I₁+1)*κ c = c^2 := by unfold κ; field_simp [show I₁+1 ≠ 0 by positivity [I₁_nonneg]]
    rwa [he] at hmul
  let f : ℝ → ℝ := fun d => (337/12:ℝ)*π^2*(I₁+1)*sqrt ((a+d)*(b+d))
  have hf : Continuous f := continuous_const.mul
    (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul
    (continuous_const.add continuous_id)))
  have hz : f 0 < c^2 := by simpa [f] using hsmall
  have he : ∀ᶠ d in 𝓝 0, f d < c^2 := hf.continuousAt (gt_mem_nhds hz)
  have he' : ∀ᶠ d in 𝓝[Ioi (0:ℝ)] 0, f d < c^2 :=
    he.filter_mono nhdsWithin_le_nhds
  have hd : ∀ᶠ d in 𝓝[Ioi (0:ℝ)] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hdf,hdp⟩ := (he'.and hd).exists
  let A := a+d
  let E := b+d
  have hA : 0 < A := by dsimp [A]; linarith
  have hE : 0 < E := by dsimp [E]; linarith
  let r := sqrt (A*E)/E
  have hr : 0 < r := by dsimp [r]; positivity
  have hrE : r*E = sqrt (A*E) := by dsimp [r]; field_simp
  refine ⟨A,E,r,hA,hE,hr,by dsimp [A]; linarith,by dsimp [E]; linarith,?_,?_⟩
  · have hsq : sqrt (A*E)^2 = A*E := sq_sqrt (by positivity)
    have heq : A = r^2*E := by dsimp [r]; rw [div_pow,hsq]; field_simp
    exact heq.le
  · rw [mul_assoc ((337/12:ℝ)*π^2*(I₁+1)) r E,hrE]
    exact hdf

/-- A subcritical slice at any actually attained time gives the global
enstrophy bound, without first requiring survival to the safe-time threshold. -/
theorem O3_of_slice (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) {T' : ℝ} (hT' : 0 < T')
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T' v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p) = 0)
    (hh : ∀ ξ t, v (-ξ,t) = cj (v (ξ,t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T')
    (hentry : Q 0 (fun ξ => v (ξ,t₀)) * Q 1 (fun ξ => v (ξ,t₀)) < (κ (4*π^2*ν))^2) :
    ∃ B, ∀ T, modeloNS.SmoothOn (ν,(S : E3 → E3)) T →
      ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B := by
  let c := 4*π^2*ν
  have hc : 0 < c := by positivity
  have hF := solF_of_sol hν hT' hv hd hh
  have hL := solucaoLocal_de_sol hν hT' hv hd hh
  obtain ⟨A,E,r,hA,hE,hr,hQA,hQE,hscale,hsmall⟩ :=
    entry_parameters hc (Q_nonneg 0 _) (Q_nonneg 1 _) hentry
  obtain ⟨C,hC⟩ := cota_energia hF.reg0
  obtain ⟨R,hR⟩ := hv.cota
  refine ⟨max C (4*π^2*E),fun T hT t ht => ?_⟩
  by_cases hle : t ≤ t₀
  · have ht' : t ∈ Ico 0 T' := ⟨ht.1,hle.trans_lt ht₀.2⟩
    have hBW : ∀ x, ∀ s ∈ Icc 0 t, ‖Ufis v (x,s)‖ ≤ R*Kp 4 :=
      fun x s _ => norm_Ufis_le hv hF hR x s
    rw [ATK.NSTerminalLocalDischarge.model_enstrophy_eq hν hL ht' hBW,
      (enstrofia_Ufis hF (Ico_subset_Icc_self ht')).2]
    exact (hC t (Ico_subset_Icc_self ht')).2.trans (le_max_left _ _)
  · have hlt : t₀ < t := lt_of_not_ge hle
    obtain ⟨U,P,hU⟩ := hT
    obtain ⟨Tw,hTw,w,hw,hwd,hwh⟩ :=
      ATK.NSClassicalConsumers.fourier_ext_before hν S hdiv hU ht
    have hTwpos := ht.1.trans_lt hTw
    have hwF := solF_of_sol hν hTwpos hw hwd hwh
    have hwL := solucaoLocal_de_sol hν hTwpos hw hwd hwh
    have hEq := sol_unique hv hw ht₀.1 ht₀.2.le (hlt.trans hTw).le
    have hf : (fun ξ => w (ξ,t₀)) = fun ξ => v (ξ,t₀) :=
      funext fun ξ => (hEq ξ t₀ ⟨ht₀.1,le_rfl⟩).symm
    have hb := barrier_after hwF ⟨ht₀.1,(hlt.trans hTw).le⟩ hA hE hr hscale hsmall
      (by rwa [hf]) (by rwa [hf]) t ⟨hlt.le,hTw.le⟩
    obtain ⟨Rw,hRw⟩ := hw.cota
    have hBW : ∀ x, ∀ s ∈ Icc 0 t, ‖Ufis w (x,s)‖ ≤ Rw*Kp 4 :=
      fun x s _ => norm_Ufis_le hw hwF hRw x s
    rw [ATK.NSTerminalLocalDischarge.model_enstrophy_eq hν hwL ⟨ht.1,hTw⟩ hBW,
      enstrofia_eq_Q hwF ⟨ht.1,hTw.le⟩]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_max_right _ _)

/-- An endpoint-only kinetic-energy certificate on a genuine time window:
slow enough loss of squared energy forces a subcritical slice. -/
theorem entry_of_energy_window {c T : ℝ} {v : E3 × ℝ → C3} (h : SolF c T v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hbudget : (Q 0 (fun ξ => v (ξ,s)))^2 <
      (Q 0 (fun ξ => v (ξ,t)))^2 + 4*c*(κ c)^2*(t-s)) :
    ∃ q ∈ Icc s t, Q 0 (fun ξ => v (ξ,q))*Q 1 (fun ξ => v (ξ,q)) < (κ c)^2 := by
  let a := fun q => Q 0 (fun ξ => v (ξ,q))
  let b := fun q => Q 1 (fun ξ => v (ξ,q))
  let f := fun q => a q ^ 2 + 4*c*(κ c)^2*q
  let f' := fun q => -(4*c)*(a q*b q) + 4*c*(κ c)^2
  change a s^2 < a t^2 + 4*c*(κ c)^2*(t-s) at hbudget
  change ∃ q ∈ Icc s t, a q*b q < (κ c)^2
  by_contra! hn
  have hsub : Icc s t ⊆ Icc 0 T := fun q hq => ⟨hs.trans hq.1,hq.2.trans ht⟩
  have hderiv : ∀ q ∈ Icc s t, HasDerivWithinAt f (f' q) (Icc s t) q := by
    intro q hq
    have h1 := (energy_derivative_exact h (hsub hq)).pow 2
    have h2 : HasDerivWithinAt (fun x : ℝ => 4*c*(κ c)^2*x)
        (4*c*(κ c)^2) (Icc 0 T) q := by
      simpa using ((hasDerivAt_id q).const_mul (4*c*(κ c)^2)).hasDerivWithinAt
    have h3 := (h1.add h2).mono hsub
    convert h3 using 1
    simp only [f',a,b]
    ring
  have hn' : ∀ q ∈ Icc s t, f' q ≤ 0 := by
    intro q hq
    have hm := mul_le_mul_of_nonneg_left (hn q hq) (by positivity [h.hc] : 0 ≤ 4*c)
    dsimp [f']
    linarith
  have anti : AntitoneOn f (Icc s t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (f' := f') (fun q hq => (hderiv q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hderiv q (interior_subset hq)).mono interior_subset
    · intro q hq
      exact hn' q (interior_subset hq)
  have hle := anti ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst
  dsimp [f] at hle
  linarith

/-- The energy-window certificate yields the genuine O3 bound directly. -/
theorem O3_of_energy_window (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) {T : ℝ} (hT : 0 < T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p) = 0)
    (hh : ∀ ξ t, v (-ξ,t) = cj (v (ξ,t)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T)
    (hbudget : (Q 0 (fun ξ => v (ξ,s)))^2 <
      (Q 0 (fun ξ => v (ξ,t)))^2 +
        4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s)) :
    ∃ B, ∀ T', modeloNS.SmoothOn (ν,(S : E3 → E3)) T' →
      ∀ t ∈ Ico 0 T', modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B := by
  obtain ⟨q,hq,hentry⟩ := entry_of_energy_window (solF_of_sol hν hT hv hd hh)
    hs hst ht.le hbudget
  exact O3_of_slice ν hν S hdiv hT hv hd hh
    (show q ∈ Ico 0 T from ⟨hs.trans hq.1,hq.2.trans_lt ht⟩) hentry

/-- Global smoothness follows from the attained energy-window certificate,
with no requirement to reach the previously chosen safe time. -/
theorem global_of_energy_window (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) {T : ℝ} (hT : 0 < T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p) = 0)
    (hh : ∀ ξ t, v (-ξ,t) = cj (v (ξ,t)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T)
    (hbudget : (Q 0 (fun ξ => v (ξ,s)))^2 <
      (Q 0 (fun ξ => v (ξ,t)))^2 +
        4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s)) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  obtain ⟨B,hB⟩ := O3_of_energy_window ν hν S hdiv hT hv hd hh hs hst ht hbudget
  by_contra hn
  obtain ⟨T',_,hS,hblow⟩ := (EnstrophyBlowupCriterion_iff_classical modeloNS).mp ATK.NSCriterio.criterio
    (ν,(S : E3 → E3)) ⟨hν,⟨S,rfl⟩,hdiv⟩ hn
  obtain ⟨q',hq',hlt⟩ := hblow B
  exact (not_lt_of_ge (hB T' hS q' hq')) hlt

/-- Necessary quantitative energy budget for a genuine non-global solution. -/
theorem failure_energy_window_budget (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) {T : ℝ} (hT : 0 < T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p) = 0)
    (hh : ∀ ξ t, v (-ξ,t) = cj (v (ξ,t)))
    (hfail : ¬ modeloNS.GlobalSmooth (ν,(S : E3 → E3)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) :
    (Q 0 (fun ξ => v (ξ,t)))^2 +
        4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s) ≤
      (Q 0 (fun ξ => v (ξ,s)))^2 := by
  by_contra! hbudget
  exact hfail (global_of_energy_window ν hν S hdiv hT hv hd hh hs hst ht hbudget)

/-- Any genuine local solution reaching the safe time yields a common
finite bound on enstrophy for every other local solution horizon. -/
theorem O3_of_reaching (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) {Tref : ℝ}
    (hreach : safeTime (4*π^2*ν) (Q 0 (v0S S)) < Tref)
    (href : modeloNS.SmoothOn (ν,(S : E3 → E3)) Tref) :
    ∃ B, ∀ T, modeloNS.SmoothOn (ν,(S : E3 → E3)) T →
      ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B := by
  let c := 4*π^2*ν
  have hc : 0 < c := by positivity
  let τ := safeTime c (Q 0 (v0S S))
  have hτ : 0 ≤ τ := safeTime_nonneg hc
  obtain ⟨Ur,Pr,hUr⟩ := href
  obtain ⟨T',hτT',v,hv,hd,hh⟩ :=
    ATK.NSClassicalConsumers.fourier_ext_before hν S hdiv hUr ⟨hτ,hreach⟩
  have hpos := hτ.trans_lt hτT'
  have hF := solF_of_sol hν hpos hv hd hh
  have hinit : (fun ξ => v (ξ,0)) = (v0S S : E3 → C3) :=
    funext fun ξ => sol_zero hpos.le hv ξ
  obtain ⟨t₀,ht₀,hentry⟩ := entry_before_safeTime hF (by rw [hinit]; exact hτT'.le)
  rw [hinit] at ht₀
  exact O3_of_slice ν hν S hdiv hpos hv hd hh ⟨ht₀.1,ht₀.2.trans_lt hτT'⟩ hentry

/-- A real solution which survives past the explicit safe time is global.
This is NOT a proof that arbitrary solutions survive that far. -/
theorem global_of_reaching (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) {Tref : ℝ}
    (hreach : safeTime (4*π^2*ν) (Q 0 (v0S S)) < Tref)
    (href : modeloNS.SmoothOn (ν,(S : E3 → E3)) Tref) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  obtain ⟨B,hB⟩ := O3_of_reaching ν hν S hdiv hreach href
  by_contra hn
  obtain ⟨T,_,hs,hblow⟩ := (EnstrophyBlowupCriterion_iff_classical modeloNS).mp ATK.NSCriterio.criterio (ν,(S : E3 → E3))
    ⟨hν,⟨S,rfl⟩,hdiv⟩ hn
  obtain ⟨t,ht,hlt⟩ := hblow B
  exact (not_lt_of_ge (hB T hs t ht)) hlt

/-- Sufficiency of the finite-time survival obligation for global
regularity. No existence to the required time is assumed by the kernel. -/
theorem global_of_all_reach
    (h : ∀ (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3),
      (∀ x, div S x = 0) →
      ∃ Tref, safeTime (4*π^2*ν) (Q 0 (v0S S)) < Tref ∧
        modeloNS.SmoothOn (ν,(S : E3 → E3)) Tref) :
    ClayStatementA modeloNS := by
  rintro ⟨ν,u⟩ ⟨hν,⟨S,hS⟩,hdiv⟩
  simp only at hν hS hdiv
  subst hS
  obtain ⟨T,hreach,hS⟩ := h ν hν S hdiv
  exact global_of_reaching ν hν S hdiv hreach hS

/-- Exact residual finite-time existence obligation. -/
def AllReachSafe : Prop :=
  ∀ (ν : ℝ) (_hν : 0 < ν) (S : SchwartzMap E3 E3),
    (∀ x, div S x = 0) →
    ∃ Tref, safeTime (4*π^2*ν) (Q 0 (v0S S)) < Tref ∧
      modeloNS.SmoothOn (ν,(S : E3 → E3)) Tref

/-- Exact equivalence with the original O3. The converse is proved via
the genuine finite maximal Fourier horizon, not by assuming a global smooth
solution automatically possesses the additional local enstrophy property. -/
theorem O3_iff_all_reach_safe : EnstrophyAPrioriBoundQ modeloNS ↔ AllReachSafe := by
  rw [EnstrophyAPrioriBound_iff_real]
  constructor
  · intro h ν hν S hdiv
    let D := dadoNS ν hν S
    have hD : DadoSim D := ⟨ip_v0 S hdiv,herm_v0 S⟩
    have hunbounded : ¬ BddAbove (Tempos D) := by
      intro hb
      let Ts := sSup (Tempos D)
      have hTs : 0 < Ts := Tstar_pos hb hD
      have he : ∀ t ∈ Ico 0 Ts, Ext D t := fun t ht => ext_of_lt hD ht.1 ht.2
      let V := glue D (Ico 0 Ts) he
      have hV : Compat D Ts V :=
        compat_glue D he Ico_subset_Ici_self fun T _ hT s hs => ⟨hs.1,hs.2.trans_lt hT⟩
      obtain ⟨hL,_,hBW⟩ := solucaoLocal_compat hν S hTs hV
      obtain ⟨B,hB⟩ := h (ν,(S : E3 → E3)) ⟨hν,⟨S,rfl⟩,hdiv⟩ Ts hTs
        ⟨_,_,hL⟩
      apply ATK.NSClassicalConsumers.maximal_excluded hν S hdiv hL hb le_rfl B
      intro t ht
      obtain ⟨R,hR⟩ := hBW t ht
      have heq := ATK.NSTerminalLocalDischarge.model_enstrophy_eq hν hL ht hR
      exact heq ▸ hB t ht
    let Tref := safeTime (4*π^2*ν) (Q 0 (v0S S)) + 1
    have hTref : 0 < Tref := by
      dsimp [Tref]
      linarith [safeTime_nonneg (c := 4*π^2*ν) (A := Q 0 (v0S S)) (by positivity)]
    obtain ⟨v,hv,hd,hh⟩ := ext_of_not_bdd hunbounded hTref.le
    exact ⟨Tref,lt_add_one _ ,_,_,solucaoLocal_de_sol hν hTref hv hd hh⟩
  · intro h d hd T _ hS
    obtain ⟨ν,u⟩ := d
    obtain ⟨hν,⟨S,hS'⟩,hdiv⟩ := hd
    simp only at hν hS' hdiv
    subst hS'
    obtain ⟨Tref,hreach,href⟩ := h ν hν S hdiv
    obtain ⟨B,hB⟩ := O3_of_reaching ν hν S hdiv hreach href
    exact ⟨B,hB T hS⟩

theorem failure_cannot_reach (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0)
    (hfail : ¬ modeloNS.GlobalSmooth (ν,(S : E3 → E3)))
    (Tref : ℝ) (hS : modeloNS.SmoothOn (ν,(S : E3 → E3)) Tref) :
    Tref ≤ safeTime (4*π^2*ν) (Q 0 (v0S S)) := by
  by_contra! hh
  exact hfail (global_of_reaching ν hν S hdiv hh hS)

/-- Picard's local construction reaches its closed Fourier horizon; the
endpoint extension theorem makes the physical survival strict. -/
theorem reach_of_picard (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0)
    (hτ : safeTime (4*π^2*ν) (Q 0 (v0S S)) ≤
      T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀) :
    ∃ Tref, safeTime (4*π^2*ν) (Q 0 (v0S S)) < Tref ∧
      modeloNS.SmoothOn (ν,(S : E3 → E3)) Tref := by
  let D := dadoNS ν hν S
  let T := T₀ D.c D.M₀
  have hD : DadoSim D := ⟨ip_v0 S hdiv,herm_v0 S⟩
  have hT : 0 < T := T₀_pos D.hc D.M₀
  obtain ⟨v,hv,hd,hh⟩ := ext_local hD
  obtain ⟨R,hR⟩ := hv.cota
  obtain ⟨w,hw,hwd,hwh⟩ := ext_step hT.le hv hd hh (hR T)
  have hT' : T < T + T₀ D.c R := lt_add_of_pos_right T (T₀_pos D.hc R)
  exact ⟨_,hτ.trans_lt hT',_,_, solucaoLocal_de_sol hν (hT.trans hT') hw hwd hwh⟩

/-- Finite survival is already unconditional when the computable safe time
is no greater than the explicit Picard horizon. -/
theorem global_of_safeTime_le_picard (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0)
    (hτ : safeTime (4*π^2*ν) (Q 0 (v0S S)) ≤
      T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  obtain ⟨T,hT,hS⟩ := reach_of_picard ν hν S hdiv hτ
  exact global_of_reaching ν hν S hdiv hT hS

/-- Per-datum a priori estimates imply actual Fourier solutions past the
safe time, by excluding the finite maximal Fourier horizon. -/
theorem reach_of_local_bounds (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0)
    (h : ∀ T, 0 < T → modeloNS.SmoothOn (ν,(S : E3 → E3)) T →
      ∃ B, ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B) :
    ∃ Tref, safeTime (4*π^2*ν) (Q 0 (v0S S)) < Tref ∧
      modeloNS.SmoothOn (ν,(S : E3 → E3)) Tref := by
  let D := dadoNS ν hν S
  have hD : DadoSim D := ⟨ip_v0 S hdiv,herm_v0 S⟩
  have hunbounded : ¬ BddAbove (Tempos D) := by
    intro hb
    let Ts := sSup (Tempos D)
    have hTs : 0 < Ts := Tstar_pos hb hD
    have he : ∀ t ∈ Ico 0 Ts, Ext D t := fun t ht => ext_of_lt hD ht.1 ht.2
    let V := glue D (Ico 0 Ts) he
    have hV : Compat D Ts V :=
      compat_glue D he Ico_subset_Ici_self fun T _ hT s hs => ⟨hs.1,hs.2.trans_lt hT⟩
    obtain ⟨hL,_,hBW⟩ := solucaoLocal_compat hν S hTs hV
    obtain ⟨B,hB⟩ := h Ts hTs ⟨_,_,hL⟩
    apply ATK.NSClassicalConsumers.maximal_excluded hν S hdiv hL hb le_rfl B
    intro t ht
    obtain ⟨R,hR⟩ := hBW t ht
    have heq := ATK.NSTerminalLocalDischarge.model_enstrophy_eq hν hL ht hR
    exact heq ▸ hB t ht
  let Tref := safeTime (4*π^2*ν) (Q 0 (v0S S)) + 1
  have hTref : 0 < Tref := by
    dsimp [Tref]
    linarith [safeTime_nonneg (c := 4*π^2*ν) (A := Q 0 (v0S S)) (by positivity)]
  obtain ⟨v,hv,hd,hh⟩ := ext_of_not_bdd hunbounded hTref.le
  exact ⟨Tref,lt_add_one _,_,_,solucaoLocal_de_sol hν hTref hv hd hh⟩

/-- Survive to safe time only in the remaining genuine high-data regime:
the zero, scale-small, and Picard-reaching classes are discharged. -/
def HighDataReach : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3), (∀ x, div S x = 0) →
    (S : E3 → E3) ≠ (fun _ => 0) →
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S →
    T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ <
      safeTime (4*π^2*ν) (Q 0 (v0S S)) →
    ∃ Tref, safeTime (4*π^2*ν) (Q 0 (v0S S)) < Tref ∧
      modeloNS.SmoothOn (ν,(S : E3 → E3)) Tref

theorem O3_iff_high_data_reach : EnstrophyAPrioriBoundQ modeloNS ↔ HighDataReach := by
  rw [O3_iff_all_reach_safe]
  constructor
  · intro h ν hν S hdiv _ _ _
    exact h ν hν S hdiv
  · intro h ν hν S hdiv
    by_cases hz : (S : E3 → E3) = fun _ => 0
    · refine ⟨safeTime (4*π^2*ν) (Q 0 (v0S S)) + 1,lt_add_one _,?_⟩
      change ∃ U P, SolucaoLocal ν (S : E3 → E3) _ U P
      rw [hz]
      exact ⟨_,_,ATK.NSTerminalLocalDischarge.zero_local ν _⟩
    by_cases hs : ATK.NSScaledSmallDataO3.ScaledSmallData ν S
    · exact reach_of_local_bounds ν hν S hdiv
        (fun T _ hT => ATK.NSScaledSmallDataO3.O3_scaled_small ν hν S hdiv hs hT)
    by_cases hτ : safeTime (4*π^2*ν) (Q 0 (v0S S)) ≤
      T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀
    · exact reach_of_picard ν hν S hdiv hτ
    · exact h ν hν S hdiv hz hs (lt_of_not_ge hτ)

/-- Replacement for the residual survival target: any attained time window
whose loss of squared kinetic energy is below its explicit budget suffices. -/
def HighDataEnergyWindow : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3), (∀ x, div S x = 0) →
    (S : E3 → E3) ≠ (fun _ => 0) →
    ¬ ATK.NSScaledSmallDataO3.ScaledSmallData ν S →
    T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ <
      safeTime (4*π^2*ν) (Q 0 (v0S S)) →
    ∃ T : ℝ, 0 < T ∧ ∃ v : E3 × ℝ → C3,
      Sol (dadoNS ν hν S) T v ∧ (∀ p : E3 × ℝ, ip p.1 (v p) = 0) ∧
      (∀ ξ t, v (-ξ,t) = cj (v (ξ,t))) ∧
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t < T ∧
        (Q 0 (fun ξ => v (ξ,s)))^2 <
          (Q 0 (fun ξ => v (ξ,t)))^2 +
            4*(4*π^2*ν)*(κ (4*π^2*ν))^2*(t-s)

theorem high_data_reach_iff_energy_window : HighDataReach ↔ HighDataEnergyWindow := by
  constructor
  · intro h ν hν S hdiv hz hsmall hpic
    obtain ⟨Tref,hreach,⟨Ur,Pr,hUr⟩⟩ := h ν hν S hdiv hz hsmall hpic
    let c := 4*π^2*ν
    have hc : 0 < c := by positivity
    let τ := safeTime c (Q 0 (v0S S))
    have hτ : 0 ≤ τ := safeTime_nonneg hc
    obtain ⟨T,hτT,v,hv,hd,hh⟩ :=
      ATK.NSClassicalConsumers.fourier_ext_before hν S hdiv hUr ⟨hτ,hreach⟩
    let t := (τ+T)/2
    have ht : t<T := by dsimp [t]; linarith
    have hτt : τ<t := by dsimp [t]; linarith
    refine ⟨T,hτ.trans_lt hτT,v,hv,hd,hh,0,t,le_rfl,hτ.trans hτt.le,ht,?_⟩
    have hinit : (fun ξ => v (ξ,0)) = (v0S S : E3 → C3) :=
      funext fun ξ => sol_zero (hτ.trans hτT.le) hv ξ
    rw [hinit,sub_zero]
    change Q 0 (v0S S)^2 < (Q 0 (fun ξ => v (ξ,t)))^2+4*c*(κ c)^2*t
    have he : 4*c*(κ c)^2*τ = Q 0 (v0S S)^2 := by
      dsimp [τ,safeTime]
      field_simp [hc.ne', (κ_pos hc).ne']
    have hlt := mul_lt_mul_of_pos_left hτt (show 0<4*c*(κ c)^2 by positivity [κ_pos hc])
    linarith [sq_nonneg (Q 0 (fun ξ => v (ξ,t)))]
  · intro h ν hν S hdiv hz hsmall hpic
    obtain ⟨T,hT,v,hv,hd,hh,s,t,hs,hst,ht,hbudget⟩ :=
      h ν hν S hdiv hz hsmall hpic
    obtain ⟨B,hB⟩ := O3_of_energy_window ν hν S hdiv hT hv hd hh hs hst ht hbudget
    exact reach_of_local_bounds ν hν S hdiv (fun T' _ hT' => ⟨B,hB T' hT'⟩)

theorem O3_iff_high_data_energy_window :
    EnstrophyAPrioriBoundQ modeloNS ↔ HighDataEnergyWindow :=
  O3_iff_high_data_reach.trans high_data_reach_iff_energy_window

theorem clayA_of_high_data_reach (h : HighDataReach) : ClayStatementA modeloNS :=
  ns_conditional ATK.NSCriterio.criterio (O3_iff_high_data_reach.mpr h)

end ATK.NSEnergySafeEntry
#print axioms ATK.NSEnergySafeEntry.energy_derivative_exact
#print axioms ATK.NSEnergySafeEntry.κ_pos
#print axioms ATK.NSEnergySafeEntry.safeTime_nonneg
#print axioms ATK.NSEnergySafeEntry.entry_before_safeTime
#print axioms ATK.NSEnergySafeEntry.barrier_after

#print axioms ATK.NSEnergySafeEntry.entry_parameters
#print axioms ATK.NSEnergySafeEntry.O3_of_reaching
#print axioms ATK.NSEnergySafeEntry.global_of_reaching
#print axioms ATK.NSEnergySafeEntry.global_of_all_reach

#print axioms ATK.NSEnergySafeEntry.O3_iff_all_reach_safe
#print axioms ATK.NSEnergySafeEntry.failure_cannot_reach

#print axioms ATK.NSEnergySafeEntry.reach_of_picard
#print axioms ATK.NSEnergySafeEntry.global_of_safeTime_le_picard

#print axioms ATK.NSEnergySafeEntry.reach_of_local_bounds
#print axioms ATK.NSEnergySafeEntry.O3_iff_high_data_reach
#print axioms ATK.NSEnergySafeEntry.clayA_of_high_data_reach

#print axioms ATK.NSEnergySafeEntry.κ_sharp_ratio
#print axioms ATK.NSEnergySafeEntry.safeTime_sharp_ratio

#print axioms ATK.NSEnergySafeEntry.O3_of_slice
#print axioms ATK.NSEnergySafeEntry.entry_of_energy_window
#print axioms ATK.NSEnergySafeEntry.global_of_energy_window
#print axioms ATK.NSEnergySafeEntry.failure_energy_window_budget

#print axioms ATK.NSEnergySafeEntry.O3_of_energy_window
#print axioms ATK.NSEnergySafeEntry.high_data_reach_iff_energy_window
#print axioms ATK.NSEnergySafeEntry.O3_iff_high_data_energy_window
