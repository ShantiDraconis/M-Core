import ATK.NSEnstrCubicWiener536

/-! Exact reciprocal-enstrophy window and necessary kinetic-energy tail
for a hypothetical unbounded maximal Fourier trajectory. The cubic
differential coefficient is derived from its actual native producer,
not assumed as a universal bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Real Set Filter Topology
open ATK.LigacaoNS ATK.NSFourierBase ATK.NSEquacao ATK.NSRegular ATK.NSEnergia
  ATK.NSContinua ATK.NSEnstrCubicWiener536 ATK.NSEnergyWindowBudget535

namespace ATK.NSEnstrEnergyTail536
noncomputable def cubicK (c : ℝ) : ℝ := 864*π^8/c^3

theorem cubicK_pos {c : ℝ} (hc : 0<c) : 0<cubicK c := by
  unfold cubicK
  positivity [pi_pos]

/-- Exact lower bound on the reciprocal squared enstrophy over any
attained positive-enstrophy interval. Positivity is a separate branch,
so no inverse of a zero residual is used. -/
theorem inverse_enstrophy_window {c T : ℝ} {v : E3×ℝ→C3}
    (h : SolF c T v) {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T)
    (hx : ∀ q∈Icc s t, 0<Q 1 (fun ξ => v (ξ,q))) :
    1/(Q 1 (fun ξ => v (ξ,s)))^2 ≤
      1/(Q 1 (fun ξ => v (ξ,t)))^2+2*cubicK c*(t-s) := by
  let x := fun q => Q 1 (fun ξ => v (ξ,q))
  let X' := fun q => ∫ ξ,‖ξ‖^(2*1)*(2*inner ℝ (v (ξ,q)) (dv c v (ξ,q)))
  let K := cubicK c
  let F := fun q => ((x q)^2)⁻¹+2*K*q
  let F' := fun q => -(2*x q*X' q)/(x q)^4+2*K
  have hsub : Icc s t⊆Icc 0 T := fun q hq => ⟨hs.trans hq.1,hq.2.trans ht⟩
  have hd (q : ℝ) (hq : q∈Icc s t) : HasDerivWithinAt F (F' q) (Icc s t) q := by
    have hxq := hx q hq
    have h1 := (((hasDerivWithinAt_Q h 1 (hsub hq)).mono hsub).pow 2).inv
      (pow_ne_zero _ hxq.ne')
    have h2 : HasDerivWithinAt (fun q : ℝ => 2*K*q) (2*K) (Icc s t) q := by
      simpa using ((hasDerivAt_id q).const_mul (2*K)).hasDerivWithinAt
    convert h1.add h2 using 1
    simp only [F',x,X',Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,Pi.pow_apply]
    field_simp [hxq.ne'] <;> ring
  have hn (q : ℝ) (hq : q∈Icc s t) : 0≤F' q := by
    have hxq : 0<x q := hx q hq
    have hD := native_enstrophy_derivative_cubic h (hsub hq)
    change X' q≤K*(x q)^3 at hD
    dsimp [F']
    rw [neg_div,add_comm,← sub_eq_add_neg,sub_nonneg]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hD (show 0≤2*x q by positivity)
    linarith only [show 2*x q*(K*(x q)^3)=2*K*(x q)^4 by ring,hh]
  have hm : MonotoneOn F (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (f' := F') (fun q hq => (hd q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hd q (interior_subset hq)).mono interior_subset
    · intro q hq
      exact hn q (interior_subset hq)
  have he := hm ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst
  change ((x s)^2)⁻¹ +2*K*s ≤ ((x t)^2)⁻¹+2*K*t at he
  simpa [one_div,x,K,mul_sub] using
    (show ((x s)^2)⁻¹ ≤ ((x t)^2)⁻¹+2*K*(t-s) by linarith only [he])

/-- On a putative finite horizon with unbounded native enstrophy, the
inverse-squared enstrophy at each positive slice has a necessary bound. -/
theorem blowup_inverse_floor {c τ : ℝ} {v : E3×ℝ→C3} (hc : 0<c)
    (hsol : ∀ T, 0<T→T<τ→SolF c T v)
    {s : ℝ} (hs : 0≤s) (hsτ : s<τ)
    (hx : ∀ q∈Ico s τ, 0<Q 1 (fun ξ => v (ξ,q)))
    (hblow : ∀ B : ℝ, ∃ t∈Ico s τ, B<Q 1 (fun ξ => v (ξ,t))) :
    1/(Q 1 (fun ξ => v (ξ,s)))^2 ≤ 2*cubicK c*(τ-s) := by
  let x := fun q => Q 1 (fun ξ => v (ξ,q))
  let K := cubicK c
  change 1/(x s)^2≤2*K*(τ-s)
  by_contra! hh
  let g := 1/(x s)^2-2*K*(τ-s)
  have hg : 0<g := sub_pos.mpr hh
  obtain ⟨t,ht,hxt⟩ := hblow (1+1/g)
  change 1+1/g<x t at hxt
  have ht0 : 0≤t := hs.trans ht.1
  let T := (t+τ)/2
  have htT : t<T := by dsimp [T]; linarith [ht.2]
  have hTτ : T<τ := by dsimp [T]; linarith [ht.2]
  have hT0 : 0<T := ht0.trans_lt htT
  have hwin := inverse_enstrophy_window (hsol T hT0 hTτ) hs ht.1 htT.le
    (fun q hq => hx q ⟨hq.1,hq.2.trans_lt ht.2⟩)
  change 1/(x s)^2 ≤ 1/(x t)^2 + 2*K*(t-s) at hwin
  have hxtpos : 0<x t := hx t ht
  have hgx : 1<g*x t := by
    have h' : 1/g<x t := by linarith [hxt]
    have h'' := (div_lt_iff₀ hg).mp h'
    simpa [mul_comm] using h'' 
  have hx1 : 1<x t := by linarith [div_pos (by norm_num : (0:ℝ)<1) hg]
  have hsmall : 1/(x t)^2<g := by
    apply (div_lt_iff₀ (sq_pos_of_pos hxtpos)).mpr
    have h := mul_lt_mul_of_pos_right hgx hxtpos
    nlinarith only [h,hx1]
  have htime : 2*K*(t-s)≤2*K*(τ-s) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le s)
      (by positivity [cubicK_pos hc])
  dsimp [g] at hsmall
  linarith only [hwin,hsmall,htime]

/-- Necessary enstrophy blowup floor, explicit coefficient and no
unjustified asymptotic equality. -/
theorem blowup_enstrophy_floor {c τ : ℝ} {v : E3×ℝ→C3} (hc : 0<c)
    (hsol : ∀ T, 0<T→T<τ→SolF c T v)
    {s : ℝ} (hs : 0≤s) (hsτ : s<τ)
    (hx : ∀ q∈Ico s τ, 0<Q 1 (fun ξ => v (ξ,q)))
    (hblow : ∀ B : ℝ, ∃ t∈Ico s τ, B<Q 1 (fun ξ => v (ξ,t))) :
    1/sqrt (2*cubicK c*(τ-s)) ≤ Q 1 (fun ξ => v (ξ,s)) := by
  let x := Q 1 (fun ξ => v (ξ,s))
  let A := 2*cubicK c*(τ-s)
  have hx0 : 0<x := hx s ⟨le_rfl,hsτ⟩
  have hA : 0<A := by positivity [cubicK_pos hc,sub_pos.mpr hsτ]
  have h := blowup_inverse_floor hc hsol hs hsτ hx hblow
  change 1/x^2≤A at h
  have hsq := (div_le_iff₀ (sq_pos_of_pos hx0)).mp h
  apply (div_le_iff₀ (sqrt_pos.mpr hA)).mpr
  have hr : (x*sqrt A)^2=A*x^2 := by rw [mul_pow,sq_sqrt hA.le]; ring
  have hp : 0≤x*sqrt A := by positivity
  rw [← hr] at hsq
  nlinarith

/-- The unavoidable lower floor integrates exactly on every closed
subinterval below the putative finite terminal horizon. -/
theorem blowup_floor_integral {A τ s t : ℝ} (hA : 0<A) (hst : s≤t) (ht : t<τ) :
    (∫ q in s..t, 1/sqrt (A*(τ-q))) =
      (2/sqrt A)*(sqrt (τ-s)-sqrt (τ-t)) := by
  let g := fun q => 1/sqrt (A*(τ-q))
  let P := fun q => -2/sqrt A*sqrt (τ-q)
  have hg : ContinuousOn g (Icc s t) := by
    unfold g
    apply continuousOn_const.div
    · fun_prop
    · intro q hq
      have hqτ : q<τ := hq.2.trans_lt ht
      exact (sqrt_pos.mpr (mul_pos hA (sub_pos.mpr hqτ))).ne'
  have hi : IntervalIntegrable g volume s t :=
    (hg.mono (by rw [uIcc_of_le hst])).intervalIntegrable
  have hd (q : ℝ) (hq : q∈Icc s t) : HasDerivAt P (g q) q := by
    have hqτ : q<τ := hq.2.trans_lt ht
    have hqpos : 0<τ-q := sub_pos.mpr hqτ
    have h1 := (hasDerivAt_const q τ).sub (hasDerivAt_id q)
    have h2 := (h1.sqrt hqpos.ne').const_mul (-2/sqrt A)
    convert h2 using 1
    · rfl
    · unfold g
      simp only [Pi.sub_apply, id_eq, zero_sub]
      rw [sqrt_mul hA.le]
      field_simp [(sqrt_pos.mpr hA).ne',(sqrt_pos.mpr hqpos).ne']
      <;> ring
  change (∫ q in s..t,g q)=_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun q hq => hd q (by rwa [uIcc_of_le hst] at hq)) hi]
  dsimp [P]
  ring

/-- Actual kinetic-energy loss required by an unbounded finite horizon.
The required near-horizon square-root tail rules out any blow-up trajectory
whose independently proved kinetic loss is o(sqrt residual-time).
This is a conditional exclusion, not existence of a blowup. -/
theorem necessary_energy_tail_of_blowup {c τ : ℝ} {v : E3×ℝ→C3} (hc : 0<c)
    (hsol : ∀ T, 0<T→T<τ→SolF c T v)
    (hx : ∀ q∈Ico (0:ℝ) τ, 0<Q 1 (fun ξ => v (ξ,q)))
    (hblow : ∀ q∈Ico (0:ℝ) τ, ∀ B : ℝ, ∃ r∈Ico q τ, B<Q 1 (fun ξ => v (ξ,r)))
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t<τ) :
    (4*c/sqrt (2*cubicK c))*(sqrt (τ-s)-sqrt (τ-t)) ≤
      Q 0 (fun ξ => v (ξ,s))-Q 0 (fun ξ => v (ξ,t)) := by
  let T := (t+τ)/2
  have htT : t<T := by dsimp [T]; linarith
  have hTτ : T<τ := by dsimp [T]; linarith
  have hT0 : 0<T := (hs.trans hst).trans_lt htT
  let h := hsol T hT0 hTτ
  let A := 2*cubicK c
  have hA : 0<A := by positivity [cubicK_pos hc]
  let g := fun q => 1/sqrt (A*(τ-q))
  have hg : ContinuousOn g (Icc s t) := by
    unfold g
    apply continuousOn_const.div
    · fun_prop
    · intro q hq
      exact (sqrt_pos.mpr (mul_pos hA (sub_pos.mpr (hq.2.trans_lt ht)))).ne'
  have hIg : IntervalIntegrable g volume s t :=
    (hg.mono (by rw [uIcc_of_le hst])).intervalIntegrable
  have hsub : Icc s t ⊆ Icc 0 T := fun q hq => ⟨hs.trans hq.1,hq.2.trans htT.le⟩
  have hIx : IntervalIntegrable (fun q => Q 1 (fun ξ => v (ξ,q))) volume s t :=
    ((continuousOn_Q h 1).mono (by rw [uIcc_of_le hst]; exact hsub)).intervalIntegrable
  have hlow (q : ℝ) (hq : q∈Icc s t) : g q ≤ Q 1 (fun ξ => v (ξ,q)) := by
    have hq0 := hs.trans hq.1
    have hqτ := hq.2.trans_lt ht
    exact blowup_enstrophy_floor hc hsol hq0 hqτ
      (fun r hr => hx r ⟨hq0.trans hr.1,hr.2⟩) (hblow q ⟨hq0,hqτ⟩)
  have hI := intervalIntegral.integral_mono_on hst hIg hIx hlow
  have hG : (∫ q in s..t, g q) =
      (2/sqrt A)*(sqrt (τ-s)-sqrt (τ-t)) := blowup_floor_integral hA hst ht
  rw [hG] at hI
  have hmul := mul_le_mul_of_nonneg_left hI (show 0≤2*c by positivity)
  have he : 2*c*((2/sqrt A)*(sqrt (τ-s)-sqrt (τ-t))) =
      (4*c/sqrt A)*(sqrt (τ-s)-sqrt (τ-t)) := by ring
  rw [he] at hmul
  have hE := kinetic_window_identity h hs hst htT.le
  change (4*c/sqrt A)*(sqrt (τ-s)-sqrt (τ-t)) ≤ _
  linarith only [hmul,hE]

/-- Exact physical conversion of the coefficient; ν retains its role
and all powers of π remain exact. -/
theorem physical_cubicK_eq (ν : ℝ) (hν : 0<ν) :
    (4*π^2)*cubicK (4*π^2*ν)/(4*π^2)^3 = 27/(32*π^2*ν^3) := by
  unfold cubicK
  field_simp [Real.pi_ne_zero,hν.ne']
  <;> ring

#print axioms cubicK_pos
#print axioms inverse_enstrophy_window
#print axioms blowup_inverse_floor
#print axioms blowup_enstrophy_floor
#print axioms blowup_floor_integral
#print axioms necessary_energy_tail_of_blowup
#print axioms physical_cubicK_eq
end ATK.NSEnstrEnergyTail536
