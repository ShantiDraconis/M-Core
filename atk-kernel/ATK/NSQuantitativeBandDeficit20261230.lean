
import ATK.NSAngularPicardStability20261230
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry
namespace ATK.NSSpectralEnergyWindow

/-- Quantitative spectral spread retained in the critical interpolation,
even for a supercritical slice. The weighted masses use the actual Fourier field. -/
theorem critical_interpolation_two_bands {f : E3 → C3} (hf : Continuous f)
    {C1 C2 C3' : ℝ} (h1 : Cota 3 C1 f) (h2 : Cota 4 C2 f) (h3 : Cota 5 C3' f)
    (hX : 0 < momentPower 1 f) {l r : ℝ} (hlr : l ≤ r)
    {L H : Set E3} (hL : MeasurableSet L) (hH : MeasurableSet H)
    (hLl : ∀ ξ ∈ L, ‖ξ‖ ≤ l) (hHr : ∀ ξ ∈ H, r ≤ ‖ξ‖) :
    (Q 1 f)^2 + momentPower 1 f * (((r-l)/2)^2 *
      min (∫ ξ in L, ‖ξ‖ * ‖f ξ‖^2) (∫ ξ in H, ‖ξ‖ * ‖f ξ‖^2)) ≤
      momentPower 1 f * momentPower 3 f := by
  let X := momentPower 1 f
  let E := Q 1 f
  let Y := momentPower 3 f
  let a := E / X
  let g := fun ξ : E3 => ‖ξ‖ * (‖ξ‖ - a)^2 * ‖f ξ‖^2
  have hgn : ∀ ξ, 0 ≤ g ξ := fun ξ => by unfold g; positivity
  have hI1 := momentPower_integrable hf 1 h1
  have hI2 := integrable_Q (k:=1) (m:=4) (by decide) hf h2
  have hI3 := momentPower_integrable hf 3 h3
  have hge : g = fun ξ : E3 => (‖ξ‖^3*‖f ξ‖^2 - (2*a)*(‖ξ‖^(2*1)*‖f ξ‖^2)) + a^2*(‖ξ‖^1*‖f ξ‖^2) := by
    funext ξ
    unfold g
    ring
  have hIg : Integrable g := by
    rw [hge]
    exact (hI3.sub (hI2.const_mul (2*a))).add (hI1.const_mul (a^2))
  have hval : (∫ ξ,g ξ) = Y - 2*a*E + a^2*X := by
    have hi := integral_add (hI3.sub (hI2.const_mul (2*a))) (hI1.const_mul (a^2))
    change (∫ ξ : E3, (‖ξ‖^3*‖f ξ‖^2 - (2*a)*(‖ξ‖^(2*1)*‖f ξ‖^2)) +
        a^2*(‖ξ‖^1*‖f ξ‖^2)) =
      (∫ ξ : E3, ‖ξ‖^3*‖f ξ‖^2 - (2*a)*(‖ξ‖^(2*1)*‖f ξ‖^2)) +
      (∫ ξ : E3, a^2*(‖ξ‖^1*‖f ξ‖^2)) at hi
    rw [integral_sub hI3 (hI2.const_mul (2*a)),integral_const_mul,integral_const_mul] at hi
    rw [hge]
    exact hi
  have hval' : X*(∫ ξ,g ξ)=X*Y-E^2 := by
    rw [hval]
    dsimp [a]
    field_simp [show X ≠ 0 from hX.ne'] <;> ring
  let w := fun ξ : E3 => ‖ξ‖*‖f ξ‖^2
  have hw : Integrable w := by simpa [w] using hI1
  let d := ((r-l)/2)^2
  have hd : 0 ≤ d := sq_nonneg _
  have hI : ∀ B : Set E3, MeasurableSet B →
      (∀ ξ ∈ B, d ≤ (‖ξ‖-a)^2) → d*(∫ ξ in B,w ξ) ≤ ∫ ξ,g ξ := by
    intro B hB hpoint
    calc
      d*(∫ ξ in B,w ξ) = ∫ ξ in B,d*w ξ := by rw [integral_const_mul]
      _ ≤ ∫ ξ in B,g ξ := by
        refine setIntegral_mono_on (hw.const_mul d).integrableOn hIg.integrableOn hB ?_
        intro ξ hξ
        have hh := mul_le_mul_of_nonneg_right (hpoint ξ hξ) (show 0 ≤ w ξ by unfold w; positivity)
        unfold g w at *
        nlinarith only [hh]
      _ ≤ ∫ ξ,g ξ := setIntegral_le_integral hIg (Eventually.of_forall hgn)
  have hbound : d*min (∫ ξ in L,w ξ) (∫ ξ in H,w ξ) ≤ ∫ ξ,g ξ := by
    by_cases ha : a ≤ (l+r)/2
    · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hd).trans
      apply hI H hH
      intro ξ hξ
      have hgap : (r-l)/2 ≤ ‖ξ‖-a := by linarith [hHr ξ hξ]
      exact pow_le_pow_left₀ (by linarith) hgap 2
    · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hd).trans
      apply hI L hL
      intro ξ hξ
      have hgap : (r-l)/2 ≤ a-‖ξ‖ := by linarith [hLl ξ hξ]
      have hsq := pow_le_pow_left₀ (by linarith) hgap 2
      dsimp [d]
      nlinarith only [hsq]
  have hh := mul_le_mul_of_nonneg_left hbound hX.le
  change X*(d*min (∫ ξ in L,w ξ) (∫ ξ in H,w ξ)) ≤ X*(∫ ξ,g ξ) at hh
  rw [hval'] at hh
  change E^2 + X*(d*min (∫ ξ in L,w ξ) (∫ ξ in H,w ξ)) ≤ X*Y
  linarith only [hh]

#print axioms critical_interpolation_two_bands

/-- The exact nonlinear square budget gives a quantitative derivative bound
without replacing the two spectral moments by their coarse interpolation. -/
theorem critical_derivative_of_squared_budget {c T η : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hηc : η ≤ c)
    (hbudget : 2*π^5*(Q 1 (fun ξ => v (ξ,t)))^2 ≤
      (c-η)^2*momentPower 3 (fun ξ => v (ξ,t))) :
    (∫ ξ, ‖ξ‖^1*(2*inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) ≤
      -2*η*momentPower 3 (fun ξ => v (ξ,t)) := by
  let f := fun ξ => v (ξ,t)
  let Y := momentPower 3 f
  let J := ∫ ξ, ‖ξ‖*‖f ξ‖*‖Bq f ξ‖
  obtain ⟨C4,h4⟩ := h.pesos 4
  obtain ⟨C5,h5⟩ := h.pesos 5
  have hf := h.cont_slice ht
  have hY : 0≤Y := momentPower_nonneg _ _
  have hJ := critical_nonlinear_pairing hf (h4 t ht) (h5 t ht) (fun ξ => h.div (ξ,t))
  have hJ0 : 0≤J := integral_nonneg fun _ => by positivity
  have hs : J^2 ≤ ((c-η)*Y)^2 := by
    change J^2≤2*π^5*Y*(Q 1 f)^2 at hJ
    have hmul := mul_le_mul_of_nonneg_right hbudget hY
    change (2*π^5*(Q 1 f)^2)*Y ≤ ((c-η)^2*Y)*Y at hmul
    nlinarith only [hJ,hmul]
  have hJle := (sq_le_sq₀ hJ0 (mul_nonneg (sub_nonneg.mpr hηc) hY)).mp hs
  have hFi := (integral_sq_le_product
    (show Measurable (fun ξ => ‖ξ‖*‖f ξ‖*‖Bq f ξ‖) from
        ((continuous_norm.mul hf.norm).mul (continuous_Bq_slice hf (h4 t ht)).norm).measurable)
    (momentPower_integrable hf 3 (h5 t ht))
    ((criticalConvolution_integrable hf (h4 t ht)).const_mul (2*π^5))
    (fun _ => by positivity) (fun _ => by positivity)
    (fun ξ => mul_nonneg (by positivity) (criticalConvolution_nonneg f ξ))
    (fun ξ => by
      have hh := mul_le_mul_of_nonneg_left (norm_Bq_sq_angular hf (h4 t ht) (fun ξ => h.div (ξ,t)) ξ)
        (show 0≤‖ξ‖^2*‖f ξ‖^2 by positivity)
      nlinarith only [hh])).1
  have hN := integral_mono (integrable_inner_Bil_power h 1 ht) hFi (fun ξ => by
    have hi : (inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re≤‖v (ξ,t)‖*‖Bil v v (ξ,t)‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [Bil_eq_Bq] at hi
    simp only [pow_one,Bil_eq_Bq]
    change ‖ξ‖*(inner ℂ (f ξ) (Bq f ξ)).re ≤ ‖ξ‖*‖f ξ‖*‖Bq f ξ‖
    calc
      _ ≤ ‖ξ‖*(‖f ξ‖*‖Bq f ξ‖) := mul_le_mul_of_nonneg_left hi (norm_nonneg ξ)
      _ = _ := by ring)
  rw [momentPower_deriv_eq h 1 ht]
  change -(2*c)*Y+2*(∫ ξ,‖ξ‖^1*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re) ≤ -2*η*Y
  change (∫ ξ,‖ξ‖^1*(inner ℂ (v (ξ,t)) (Bil v v (ξ,t))).re) ≤ J at hN
  nlinarith only [hN,hJle]

/-- Finite-time entry into the original O3 consumer from a quantitative
spectral dissipation margin; no assumed global solution is used. -/
theorem global_of_uniform_spectral_budget (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) {τ η Ymin : ℝ}
    (hτ : τ ∈ Ico 0 T) (hη : 0<η) (hηc : η≤4*π^2*ν) (_hYm : 0<Ymin)
    (hmargin : ∀ q ∈ Icc 0 τ,
      2*π^5*(Q 1 (fun ξ => v (ξ,q)))^2 ≤
      (4*π^2*ν-η)^2*momentPower 3 (fun ξ => v (ξ,q)))
    (hY : ∀ q ∈ Icc 0 τ, Ymin ≤ momentPower 3 (fun ξ => v (ξ,q)))
    (hbudget : momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν)+2*η*Ymin*τ) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  let c := 4*π^2*ν
  have h := solF_of_sol hν hT hv hd hh
  let f := fun q => momentPower 1 (fun ξ => v (ξ,q)) + 2*η*Ymin*q
  let f' := fun q => (∫ ξ, ‖ξ‖^1*(2*inner ℝ (v (ξ,q)) (dv c v (ξ,q)))) + 2*η*Ymin
  have hsub : Icc (0:ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2.le
  have hder : ∀ q ∈ Icc 0 τ, HasDerivWithinAt f (f' q) (Icc 0 τ) q := by
    intro q hq
    have h1 := hasDerivWithinAt_momentPower h 1 (hsub hq)
    have h2 : HasDerivWithinAt (fun x : ℝ => 2*η*Ymin*x) (2*η*Ymin) (Icc 0 T) q := by
      simpa using ((hasDerivAt_id q).const_mul (2*η*Ymin)).hasDerivWithinAt
    exact (h1.add h2).mono hsub
  have hneg : ∀ q ∈ Icc 0 τ, f' q ≤ 0 := by
    intro q hq
    have hq' := critical_derivative_of_squared_budget h (hsub hq) hηc (hmargin q hq)
    have hm := mul_le_mul_of_nonneg_left (hY q hq) (show 0≤2*η by positivity)
    dsimp [f']
    nlinarith only [hq',hm]
  have hanti : AntitoneOn f (Icc 0 τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) τ)
      (f' := f') (fun q hq => (hder q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hder q (interior_subset hq)).mono interior_subset
    · intro q hq
      exact hneg q (interior_subset hq)
  have hle := hanti ⟨le_rfl,hτ.1⟩ ⟨hτ.1,le_rfl⟩ hτ.1
  have hinit : (fun ξ => v (ξ,0))=(v0S S:E3 → C3) :=
    funext fun ξ => sol_zero hT.le hv ξ
  dsimp [f] at hle
  rw [hinit] at hle
  have hcap : momentPower 1 (fun ξ => v (ξ,τ)) ≤ angularCap c := by
    dsimp [c]
    linarith only [hle,hbudget]
  obtain ⟨q,hq,he⟩ := angular_closed_slice_attains_entry h hτ hcap
  obtain ⟨B,hB⟩ := O3_of_angular_slice ν hν S hdiv hT hv hd hh hq he
  exact global_of_O3_datum ν hν S hdiv ⟨B,hB⟩

#print axioms critical_derivative_of_squared_budget
#print axioms global_of_uniform_spectral_budget


/-- The lower third moment is forced on every slice of a hypothetical
failure. Its exact coefficient uses only the initial kinetic energy. -/
theorem lower_third_moment_of_failure (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    (hfail : ¬modeloNS.GlobalSmooth (ν,(S:E3→E3)))
    (hA0 : 0<Q 0 (v0S S)) {t : ℝ} (ht : t∈Ico 0 T) :
    (angularCap (4*π^2*ν))^3/(Q 0 (v0S S))^2 ≤ momentPower 3 (fun ξ => v (ξ,t)) := by
  let c := 4*π^2*ν
  let A0 := Q 0 (v0S S)
  let f := fun ξ => v (ξ,t)
  let X := momentPower 1 f
  let E := Q 1 f
  let Y := momentPower 3 f
  have h := solF_of_sol hν hT hv hd hh
  have hcap : angularCap c < X := failure_strictly_above_angular_cap ν hν S hdiv hT hv hd hh hfail ht
  have hcap0 : 0<angularCap c := angularCap_pos (by dsimp [c]; positivity)
  have hX : 0<X := hcap0.trans hcap
  have hE : 0≤E := Q_nonneg _ _
  have hAanti : AntitoneOn (fun q => Q 0 (fun ξ => v (ξ,q))) (Icc 0 T) := by
    refine antitoneOn_of_deriv (fun q hq => energy_derivative_exact h hq) ?_
    intro q hq
    have hp := mul_nonneg (show 0≤2*c by dsimp [c]; positivity) (Q_nonneg 1 (fun ξ => v (ξ,q)))
    change -(2*c)*Q 1 (fun ξ => v (ξ,q)) ≤ 0
    linarith
  have hinit : (fun ξ => v (ξ,0))=(v0S S:E3 → C3) :=
    funext fun ξ => sol_zero hT.le hv ξ
  have hA : Q 0 f ≤ A0 := by
    have ha := hAanti ⟨le_rfl,hT.le⟩ (Ico_subset_Icc_self ht) ht.1
    change Q 0 f ≤ Q 0 (fun ξ => v (ξ,0)) at ha
    rw [hinit] at ha
    exact ha
  obtain ⟨C3,h3⟩ := h.pesos 3
  obtain ⟨C4,h4⟩ := h.pesos 4
  obtain ⟨C5,h5⟩ := h.pesos 5
  have h1 := angular_energy_interpolation (h.cont_slice (Ico_subset_Icc_self ht)) (h4 t (Ico_subset_Icc_self ht))
  have h2 := critical_interpolation_strict (h.cont_slice (Ico_subset_Icc_self ht))
    (h3 t (Ico_subset_Icc_self ht)) (h4 t (Ico_subset_Icc_self ht))
    (h5 t (Ico_subset_Icc_self ht)) hX
  have h1' : X^2 ≤ A0*E := h1.trans (mul_le_mul_of_nonneg_right hA hE)
  have hsq := pow_le_pow_left₀ (sq_nonneg X) h1' 2
  have hmul := mul_le_mul_of_nonneg_left h2.le (sq_nonneg A0)
  have h4bound : X^4 ≤ A0^2*X*Y := by
    change (X^2)^2 ≤ (A0*E)^2 at hsq
    change A0^2*E^2 ≤ A0^2*(X*Y) at hmul
    nlinarith only [hsq,hmul]
  have h3bound : X^3 ≤ A0^2*Y := by
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad hX
    nlinarith only [h4bound,hbad']
  have hcube := pow_le_pow_left₀ hcap0.le hcap.le 3
  apply (div_le_iff₀ (sq_pos_of_pos hA0)).2
  change angularCap c ^ 3 ≤ Y*A0^2
  linarith only [hcube,h3bound]

/-- Stronger global producer: the positive third-moment lower bound is no
longer a premise. The hypothetical failure itself forces it uniformly. -/
theorem global_of_uniform_spectral_budget_initial_energy (ν : ℝ) (hν : 0<ν)
    (S : SchwartzMap E3 E3) (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) {τ η : ℝ}
    (hτ : τ ∈ Ico 0 T) (hη : 0<η) (hηc : η≤4*π^2*ν)
    (hA0 : 0<Q 0 (v0S S))
    (hmargin : ∀ q ∈ Icc 0 τ,
      2*π^5*(Q 1 (fun ξ => v (ξ,q)))^2 ≤
      (4*π^2*ν-η)^2*momentPower 3 (fun ξ => v (ξ,q)))
    (hbudget : momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν) +
      2*η*((angularCap (4*π^2*ν))^3/(Q 0 (v0S S))^2)*τ) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  by_contra hn
  exact hn (global_of_uniform_spectral_budget ν hν S hdiv hT hv hd hh hτ hη hηc
    (by positivity [angularCap_pos (show 0<4*π^2*ν by positivity)])
    hmargin (fun q hq => lower_third_moment_of_failure ν hν S hdiv hT hv hd hh hn hA0
      ⟨hq.1,hq.2.trans_lt hτ.2⟩) hbudget)

#print axioms lower_third_moment_of_failure
#print axioms global_of_uniform_spectral_budget_initial_energy


/-- Replay the genuine global consumer using weighted mass on two separated
frequency bands instead of the unresolved nonlinear residual itself. -/
theorem global_of_uniform_band_spread (ν : ℝ) (hν : 0<ν)
    (S : SchwartzMap E3 E3) (hdiv : ∀ x, div S x=0) {T : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol (dadoNS ν hν S) T v)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) {τ η l r : ℝ}
    (hτ : τ ∈ Ico 0 T) (hη : 0<η) (hηc : η≤4*π^2*ν)
    (hA0 : 0<Q 0 (v0S S)) (hlr : l ≤ r)
    {L H : Set E3} (hL : MeasurableSet L) (hH : MeasurableSet H)
    (hLl : ∀ ξ ∈ L, ‖ξ‖ ≤ l) (hHr : ∀ ξ ∈ H, r ≤ ‖ξ‖)
    (hspread : ∀ q ∈ Icc 0 τ,
      let f := fun ξ => v (ξ,q)
      let δ := ((r-l)/2)^2 * min (∫ ξ in L, ‖ξ‖ * ‖f ξ‖^2)
          (∫ ξ in H, ‖ξ‖ * ‖f ξ‖^2)
      2*π^5*(momentPower 1 f*momentPower 3 f - momentPower 1 f*δ) ≤
        (4*π^2*ν-η)^2*momentPower 3 f)
    (hbudget : momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν) +
      2*η*((angularCap (4*π^2*ν))^3/(Q 0 (v0S S))^2)*τ) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  by_contra hn
  apply hn
  refine global_of_uniform_spectral_budget_initial_energy ν hν S hdiv hT hv hd hh
    hτ hη hηc hA0 ?_ hbudget
  intro q hq
  have ht : q∈Ico 0 T := ⟨hq.1,hq.2.trans_lt hτ.2⟩
  have h := solF_of_sol hν hT hv hd hh
  obtain ⟨C3,h3⟩ := h.pesos 3
  obtain ⟨C4,h4⟩ := h.pesos 4
  obtain ⟨C5,h5⟩ := h.pesos 5
  have hX := (angularCap_pos (show 0<4*π^2*ν by positivity)).trans
    (failure_strictly_above_angular_cap ν hν S hdiv hT hv hd hh hn ht)
  have hvar := critical_interpolation_two_bands (h.cont_slice (Ico_subset_Icc_self ht))
    (h3 q (Ico_subset_Icc_self ht)) (h4 q (Ico_subset_Icc_self ht)) (h5 q (Ico_subset_Icc_self ht))
    hX hlr hL hH hLl hHr
  have hs := hspread q hq
  dsimp only at hs
  have hp := mul_le_mul_of_nonneg_left hvar (show 0≤2*π^5 by positivity)
  linarith only [hs,hp]

#print axioms global_of_uniform_band_spread

end ATK.NSSpectralEnergyWindow

