import ATK.YMSparseTimeOS20261231
import ATK.YMContinuumSpectralSupport20261231

/-! Adjacent-block ratio test for the original OS semigroup. The test
is a multiplicative inequality, not division by a projected zero.
One block per observable and time step is sufficient; continuum fidelity
and a strictly positive physical rate remain independent premises. -/
set_option autoImplicit false
open Filter Topology Set
open scoped InnerProductSpace
namespace ATK.YMBlockRatioOS536
open ATK.OSTransferencia ATK.YMSparseTimeOS

/-- A single adjacent-block product inequality in a nonnegative log-convex
sequence controls the very first ratio, including vanishing fibers. -/
theorem first_ratio_le_of_block {a : ℕ→ℝ} {r : ℝ} (hr : 0≤r)
    (ha : ∀ n, 0≤a n) (hcv : ∀ n, a (n+1)^2≤a n*a (n+2))
    (n : ℕ) (hb : a (n+1)≤r*a n) : a 1≤r*a 0 := by
  by_contra! hfail
  have h1pos : 0<a 1 := (mul_nonneg hr (ha 0)).trans_lt hfail
  have h0pos : 0<a 0 := by
    by_contra! hn
    have hz : a 0=0 := le_antisymm hn (ha 0)
    have h := hcv 0
    simp [hz] at h
    nlinarith
  have hstrict : ∀ k, 0<a k ∧ r*a k<a (k+1) := by
    intro k
    induction k with
    | zero => exact ⟨h0pos,hfail⟩
    | succ k ih =>
      have hp : 0<a (k+1) := (mul_nonneg hr ih.1.le).trans_lt ih.2
      refine ⟨hp,lt_of_mul_lt_mul_right ?_ ih.1.le⟩
      calc
        (r*a (k+1))*a k = (r*a k)*a (k+1) := by ring
        _ < a (k+1)^2 := by rw [pow_two]; exact mul_lt_mul_of_pos_right ih.2 hp
        _ ≤ a k*a (k+2) := hcv k
        _ = a (k+2)*a k := by ring
  exact (not_lt_of_ge hb) (hstrict n).2

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (D : DadosOS V)

noncomputable def connected (f : V) (t : ℝ) : ℂ :=
  D.B f (D.S t f)-D.B f D.Ω*D.B D.Ω f

theorem connected_centered (f : V) (s : ℝ) (hs : 0≤s) :
    connected D f s =
      ⟪D.ι (f-D.B D.Ω f • D.Ω),D.P s (D.ι (f-D.B D.Ω f • D.Ω))⟫_ℂ := by
  let c := D.B D.Ω f
  have hΩf : D.B D.Ω (D.S s f) = c := by rw [D.S_symm s hs,D.S_Ω s hs]
  unfold connected
  change _ = ⟪D.ι (f-c • D.Ω),D.P s (D.ι (f-c • D.Ω))⟫_ℂ
  rw [D.P_ι hs,D.inner_ι,map_sub,map_smul,D.S_Ω s hs,D.B_sub_left,
    D.B_sub_right,D.B_sub_right,D.smul_left,D.smul_left,D.B_smul_right,
    D.B_smul_right,D.B_ΩΩ,hΩf]
  ring

theorem connected_norm_eq_correlation (f : V) (s : ℝ) (hs : 0≤s) :
    ‖connected D f s‖ = correlation D (D.ι (f-D.B D.Ω f • D.Ω)) s := by
  let w := D.ι (f-D.B D.Ω f • D.Ω)
  rw [connected_centered D f s hs]
  change ‖⟪w,D.P s w⟫_ℂ‖ = (⟪w,D.P s w⟫_ℂ).re
  have he : D.P s = (D.P (s/2)).comp (D.P (s/2)) := by
    rw [← D.P_add _ _ (by linarith) (by linarith)]
    congr 1
    ring
  rw [he,ContinuousLinearMap.comp_apply,← D.P_symm _ (by positivity),
    inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- Direct actual connected OS correlation bound from just one block.
No bounded prefactor assumption and no division by correlations. -/
theorem connected_first_ratio_of_block (f : V) (t r : ℝ) (ht : 0≤t) (hr : 0≤r)
    (n : ℕ)
    (hb : ‖connected D f (((n:ℝ)+1)*t)‖ ≤
      r*‖connected D f ((n:ℝ)*t)‖) :
    ‖connected D f t‖ ≤ r*‖connected D f 0‖ := by
  let a := fun k : ℕ => ‖connected D f ((k:ℝ)*t)‖
  have ha : ∀ k, 0≤a k := fun k => norm_nonneg _
  have hcv (k : ℕ) : a (k+1)^2≤a k*a (k+2) := by
    let w := D.ι (f-D.B D.Ω f • D.Ω)
    have hh := correlation_midpoint_logconvex D w ((k:ℝ)*t)
      (((k:ℝ)+2)*t) (by positivity) (by positivity)
    have he : ((k:ℝ)*t+((k:ℝ)+2)*t)/2 = ((k:ℝ)+1)*t := by ring
    rw [he] at hh
    dsimp [a]
    push_cast
    rw [connected_norm_eq_correlation D f _ (by positivity),
      connected_norm_eq_correlation D f _ (by positivity),
      connected_norm_eq_correlation D f _ (by positivity)]
    exact hh
  have hbb : a (n+1)≤r*a n := by simpa [a] using hb
  have hfirst := first_ratio_le_of_block hr ha hcv n hbb
  simpa [a] using hfirst

/-- Exact OS gap consumer from observable-dependent adjacent-block tests. -/
theorem os_gap_of_adjacent_blocks (m : ℝ)
    (hfamily : ∀ f : V, ∀ t≥0, ∃ n : ℕ,
      ‖connected D f (((n:ℝ)+1)*t)‖ ≤
        Real.exp (-(m*t))*‖connected D f ((n:ℝ)*t)‖)
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ=0) (t : ℝ) (ht : 0≤t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply D.lacuna_OS (m:=m) _ w hw t ht
  intro f
  refine ⟨‖connected D f 0‖,?_⟩
  intro s hs
  obtain ⟨n,hn⟩ := hfamily f s hs
  have h := connected_first_ratio_of_block D f s (Real.exp (-(m*s)))
    hs (Real.exp_pos _).le n hn
  simpa [connected,mul_comm] using h

/-- Translation of a centered correlation is the same native OS correlation
of the time-shifted observable; all shifts here are exact semigroup shifts. -/
theorem connected_shift_norm (f : V) (s t : ℝ) (hs : 0≤s) (ht : 0≤t) :
    ‖connected D (D.S (s/2) f) t‖ = ‖connected D f (s+t)‖ := by
  let c := D.B D.Ω f
  have hΩ : D.B D.Ω (D.S (s/2) f) = c := by
    rw [D.S_symm _ (by positivity),D.S_Ω _ (by positivity)]
  let w := D.ι (f-c • D.Ω)
  have hshift : D.ι (D.S (s/2) f-D.B D.Ω (D.S (s/2) f) • D.Ω) =
      D.P (s/2) w := by
    rw [hΩ,D.P_ι (by positivity),map_sub,map_smul,D.S_Ω _ (by positivity)]
  rw [connected_norm_eq_correlation D _ _ ht,
    connected_norm_eq_correlation D _ _ (add_nonneg hs ht),hshift]
  unfold correlation
  change (⟪D.P (s/2) w,D.P t (D.P (s/2) w)⟫_ℂ).re =
    (⟪w,D.P (s+t) w⟫_ℂ).re
  rw [D.P_symm _ (by positivity),
    ← ContinuousLinearMap.comp_apply (D.P t) (D.P (s/2)),
    ← D.P_add t (s/2) ht (by positivity),
    ← ContinuousLinearMap.comp_apply (D.P (s/2)) (D.P (t+s/2)),
    ← D.P_add (s/2) (t+s/2) (by positivity) (by positivity)]
  rw [show s/2+(t+s/2)=s+t by ring]

/-- A single positive physical time step is sufficient. For every
observable, only one adjacent-block ratio at this step is requested.
Time shifts stay among the original observables, allowing exact
iteration of the bound before the native OS gap consumer. -/
theorem os_gap_of_fixed_step_blocks (m step : ℝ) (hm : 0≤m) (hstep : 0<step)
    (hfamily : ∀ f : V, ∃ n : ℕ,
      ‖connected D f (((n:ℝ)+1)*step)‖ ≤
        Real.exp (-(m*step))*‖connected D f ((n:ℝ)*step)‖)
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ=0) (t : ℝ) (ht : 0≤t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  have hone (f : V) : ‖connected D f step‖ ≤
      Real.exp (-(m*step))*‖connected D f 0‖ := by
    obtain ⟨n,hn⟩ := hfamily f
    exact connected_first_ratio_of_block D f step _ hstep.le (Real.exp_pos _).le n hn
  have hpowers (f : V) (n : ℕ) :
      ‖connected D f ((n:ℝ)*step)‖ ≤
        ‖connected D f 0‖*Real.exp (-(m*((n:ℝ)*step))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let s := (n:ℝ)*step
      have hs : 0≤s := by positivity
      have h := hone (D.S (s/2) f)
      rw [connected_shift_norm D f s step hs hstep.le,
        connected_shift_norm D f s 0 hs le_rfl,add_zero] at h
      have hsum : (((n+1:ℕ):ℝ)*step)=s+step := by
        dsimp [s]
        push_cast
        ring
      rw [hsum]
      calc
        _ ≤ Real.exp (-(m*step))*‖connected D f s‖ := h
        _ ≤ Real.exp (-(m*step))*(‖connected D f 0‖*
            Real.exp (-(m*s))) := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by
          rw [mul_left_comm,← Real.exp_add]
          congr 2
          ring
  apply D.lacuna_OS (m:=m) _ w hw t ht
  intro f
  refine ⟨‖connected D f 0‖*Real.exp (m*step),fun u hu => ?_⟩
  let n : ℕ := ⌊u/step⌋₊
  have hlo : (n:ℝ)*step ≤ u :=
    (le_div_iff₀ hstep).mp (Nat.floor_le (div_nonneg hu hstep.le))
  have hhi : u ≤ (n:ℝ)*step+step := by
    have h := (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one (u/step))
    linarith only [h]
  have hmex : Real.exp (-(m*((n:ℝ)*step))) ≤
      Real.exp (m*step)*Real.exp (-(m*u)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left hhi hm
    linarith only [h]
  have hmono : ‖connected D f u‖ ≤ ‖connected D f ((n:ℝ)*step)‖ := by
    rw [connected_norm_eq_correlation D f u hu,
      connected_norm_eq_correlation D f _ (by positivity)]
    exact correlation_antitone D _ _ _ (by positivity) hlo
  have hbound := (hmono.trans (hpowers f n)).trans
    (mul_le_mul_of_nonneg_left hmex (norm_nonneg _))
  simpa [connected,mul_assoc] using hbound

/-- Faithful limits of two adjacent sampled powers per observable and
time step transfer the block test. Unlike the earlier full transfer norm
gate, only the stated diagonal ratio estimate is needed at finite volume. -/
theorem os_gap_of_sampled_adjacent_blocks
    (m : ℝ)
    (H : ℕ→Type*) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    (S : ∀ n, H n →L[ℂ] H n) (v : ∀ _f : V, ∀ n, H n)
    (a : ℕ→ℝ) (ha : ∀ n, 0<a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hfamily : ∀ f : V, ∀ t≥0, ∃ k : ℕ,
      (∀ n, ‖⟪v f n, ((S n)^((k+1)*ATK.YMContinuumSpectralSupport.timeSample (a n) t)) (v f n)⟫_ℂ‖ ≤
        Real.exp (-(m*(a n*(ATK.YMContinuumSpectralSupport.timeSample (a n) t : ℝ))))*
        ‖⟪v f n, ((S n)^(k*ATK.YMContinuumSpectralSupport.timeSample (a n) t)) (v f n)⟫_ℂ‖) ∧
      Tendsto (fun n => ⟪v f n, ((S n)^((k+1)*ATK.YMContinuumSpectralSupport.timeSample (a n) t)) (v f n)⟫_ℂ)
        atTop (𝓝 (connected D f (((k:ℝ)+1)*t))) ∧
      Tendsto (fun n => ⟪v f n, ((S n)^(k*ATK.YMContinuumSpectralSupport.timeSample (a n) t)) (v f n)⟫_ℂ)
        atTop (𝓝 (connected D f ((k:ℝ)*t))))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ=0) (t : ℝ) (ht : 0≤t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply os_gap_of_adjacent_blocks D m _ w hw t ht
  intro f s hs
  obtain ⟨k,hineq,hplus,hbase⟩ := hfamily f s hs
  refine ⟨k,?_⟩
  have hsample := ATK.YMContinuumSpectralSupport.timeSample_tendsto a ha ha0 hs
  have hex : Tendsto (fun n => Real.exp (-(m*(a n*(ATK.YMContinuumSpectralSupport.timeSample (a n) s : ℝ)))))
      atTop (𝓝 (Real.exp (-(m*s)))) :=
    (Real.continuous_exp.tendsto _).comp (((tendsto_const_nhds (x:=m)).mul hsample).neg)
  exact le_of_tendsto_of_tendsto' hplus.norm (hex.mul hbase.norm) hineq

/-- Native final consumer from two faithful sampled diagonal moments
at one positive time step per observable. The finite inequality is a
ratio bound between these moments, not a full operator norm estimate. -/
theorem os_gap_of_sampled_fixed_step_blocks
    (m step : ℝ) (hm : 0≤m) (hstep : 0<step)
    (H : ℕ→Type*) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    (S : ∀ n, H n →L[ℂ] H n) (v : ∀ _f : V, ∀ n, H n)
    (a : ℕ→ℝ) (ha : ∀ n, 0<a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hfamily : ∀ f : V, ∃ k : ℕ,
      (∀ n, ‖⟪v f n, ((S n)^((k+1)*ATK.YMContinuumSpectralSupport.timeSample (a n) step)) (v f n)⟫_ℂ‖ ≤
        Real.exp (-(m*(a n*(ATK.YMContinuumSpectralSupport.timeSample (a n) step : ℝ))))*
        ‖⟪v f n, ((S n)^(k*ATK.YMContinuumSpectralSupport.timeSample (a n) step)) (v f n)⟫_ℂ‖) ∧
      Tendsto (fun n => ⟪v f n, ((S n)^((k+1)*ATK.YMContinuumSpectralSupport.timeSample (a n) step)) (v f n)⟫_ℂ)
        atTop (𝓝 (connected D f (((k:ℝ)+1)*step))) ∧
      Tendsto (fun n => ⟪v f n, ((S n)^(k*ATK.YMContinuumSpectralSupport.timeSample (a n) step)) (v f n)⟫_ℂ)
        atTop (𝓝 (connected D f ((k:ℝ)*step))))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ=0) (t : ℝ) (ht : 0≤t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply os_gap_of_fixed_step_blocks D m step hm hstep _ w hw t ht
  intro f
  obtain ⟨k,hineq,hplus,hbase⟩ := hfamily f
  refine ⟨k,?_⟩
  have hsample := ATK.YMContinuumSpectralSupport.timeSample_tendsto a ha ha0 hstep.le
  have hex : Tendsto (fun n => Real.exp (-(m*(a n*(ATK.YMContinuumSpectralSupport.timeSample (a n) step : ℝ)))))
      atTop (𝓝 (Real.exp (-(m*step)))) :=
    (Real.continuous_exp.tendsto _).comp (((tendsto_const_nhds (x:=m)).mul hsample).neg)
  exact le_of_tendsto_of_tendsto' hplus.norm (hex.mul hbase.norm) hineq

#print axioms first_ratio_le_of_block
#print axioms connected_centered
#print axioms connected_norm_eq_correlation
#print axioms connected_first_ratio_of_block
#print axioms os_gap_of_adjacent_blocks
#print axioms connected_shift_norm
#print axioms os_gap_of_fixed_step_blocks
#print axioms os_gap_of_sampled_adjacent_blocks
#print axioms os_gap_of_sampled_fixed_step_blocks
end ATK.YMBlockRatioOS536
