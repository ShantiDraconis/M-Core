import ATK.N5RealApproximants

open Complex Real Filter Topology Metric Set MeasureTheory Polynomial
noncomputable section
namespace ATK.N5TerminalReplay
open ATK.DBN ATK.DBNF ATK.N6Montagem ATK.CalorFaixa ATK.N5ShiftedWeights ATK.N5RealApproximants

theorem fixed_pos (s a : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 < fixedWeight ATK.XiPhi.Phi s a n u :=
  mul_pos (peso_pos s hu) (pow_pos (Real.cosh_pos _) n)

theorem iter_nonzero (s a : ℝ) (n : ℕ) :
    (Mfun a)^[n] (H s) 0 ≠ 0 := by
  have h := fixed_transform_iterate ATK.XiPhi.Phi ATK.XiCresc.continuousOn_Phi
    (fun u hu => ATK.XiCresc.Phi_cota hu) s a n
  change transform (fixedWeight ATK.XiPhi.Phi s a n) = (Mfun a)^[n] (H s) at h
  rw [← h]
  have hI := fixed_integrable ATK.XiPhi.Phi ATK.XiCresc.continuousOn_Phi
    (fun u hu => ATK.XiCresc.Phi_cota hu) s a n 0
  have hint : IntegrableOn (fixedWeight ATK.XiPhi.Phi s a n) (Ioi 0) := by
    have hi := hI.re
    simpa [IntegrableOn] using hi
  have he : transform (fixedWeight ATK.XiPhi.Phi s a n) 0 =
      ((∫ u in Ioi (0:ℝ), fixedWeight ATK.XiPhi.Phi s a n u : ℝ):ℂ) := by
    rw [transform,← integral_complex_ofReal]
    congr 1
    funext u
    simp
  rw [he,Complex.ofReal_ne_zero]
  apply ne_of_gt
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hs : Ioi (0:ℝ) ⊆ Function.support (fixedWeight ATK.XiPhi.Phi s a n) ∩ Ioi 0 :=
      fun u hu => ⟨(fixed_pos s a n (le_of_lt hu)).ne',hu⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hs)
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (fixed_pos s a n (le_of_lt hu)).le

theorem iter_real_zeros (s : ℝ) (hs : s ∈ S) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∀ z, (Mfun a)^[n] (H s) z = 0 → z.im^2 ≤ 0 := by
  let Fp : ℕ → ℂ → ℂ := fun N => (Mfun a)^[n] (fun z => ((p s N).map (algebraMap ℝ ℂ)).eval z)
  have hlim : ∀ z0 r, TendstoUniformlyOn Fp ((Mfun a)^[n] (H s)) atTop (closedBall z0 r) :=
    iter_Mfun_tendsto (p_uniform s hs) n
  have hFp : ∀ N, Fp N = fun z => (((op (a^2) ((p s N).natDegree+1))^[n] (p s N)).map
      (algebraMap ℝ ℂ)).eval z := fun N => iter_Mfun_poly (p s N) (by omega) n
  have hzF : ∀ N z, Fp N z = 0 → z.im^2 ≤ 0 := by
    intro N z hz
    rw [hFp N] at hz
    have hne := (iter_spec (a^2) ((p s N).natDegree+1) (p_nonzero s N) n).1
    have hm := (mem_roots (Polynomial.map_ne_zero hne)).mpr hz
    have h := raizes_iter (p_nonzero s N) (by omega) (pow_pos ha 2) (show 0 ≤ (0:ℝ) by norm_num) (p_roots s hs N) n z hm
    rwa [max_eq_right (by linarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sq_nonneg a)] : 0 - (n:ℝ)*a^2 ≤ 0)] at h
  have hdiffF : ∀ N, Differentiable ℂ (Fp N) := fun N => by
    rw [hFp N]
    exact Polynomial.differentiable _
  exact hurwitz_faixa le_rfl hdiffF (iter_Mfun_differentiable a (H_differentiable s) n)
    (iter_nonzero s a n) hlim hzF

theorem N5 : ∀ s ∈ S, ∀ t, s ≤ t → t ∈ S := by
  intro s hs t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact hs
  · let d := t-s
    have hd : 0 < d := by dsimp [d]; linarith
    have hts : s+d=t := by dsimp [d]; ring
    have hlim : ∀ z0 r, TendstoUniformlyOn
        (fun n : ℕ => (Mfun (Real.sqrt (2*d/n)))^[n] (H s))
        (H t) atTop (closedBall z0 r) := by
      intro z0 r
      rw [← hts]
      exact ATK.N5ExactThermalAdapter.shifted_scheme s hd.le z0 r
    have hreal : ∀ (n : ℕ) z, (Mfun (Real.sqrt (2*d/n)))^[n] (H s) z = 0 → z.im^2 ≤ 0 := by
      intro n z hz
      by_cases hn : n=0
      · subst n
        have hh := hs z hz
        simp [hh]
      · have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        exact iter_real_zeros s hs (Real.sqrt_pos.mpr (by positivity)) n z hz
    intro z hz
    have h := hurwitz_faixa le_rfl
      (fun n => iter_Mfun_differentiable _ (H_differentiable s) n)
      (H_differentiable t) (H_ne_zero_at_zero t) hlim hreal z hz
    exact pow_eq_zero_iff (n:=2) (by norm_num) |>.mp (le_antisymm h (sq_nonneg _))


/-- Discharge precisely the upward-closure parameter of the original DBN consumer. -/
theorem original_consumer_DBN (hne : S.Nonempty) (hb : BddBelow S)
    (hcl : IsClosed S) (hΛ : Lambda ≤ 0) : RiemannHypothesis :=
  ATK.DBN.rh_of_Lambda_le_zero hne hb hcl N5 hΛ

/-- Same exact proof term discharges the second historical consumer. -/
theorem original_consumer_DBNF (hne : S.Nonempty) (hb : BddBelow S) :
    RiemannHypothesis ↔ Lambda ≤ 0 :=
  ATK.DBNF.rh_iff_Lambda_le_zero' hne hb N5

end ATK.N5TerminalReplay
#print axioms ATK.N5TerminalReplay.fixed_pos
#print axioms ATK.N5TerminalReplay.iter_nonzero
#print axioms ATK.N5TerminalReplay.iter_real_zeros
#print axioms ATK.N5TerminalReplay.N5

#print axioms ATK.N5TerminalReplay.original_consumer_DBN
#print axioms ATK.N5TerminalReplay.original_consumer_DBNF
