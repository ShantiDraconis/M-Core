import ATK.BSDContinuationBound

namespace ATK.BSDLValueFour
open ATK.BSDDirichletBound

private noncomputable abbrev term4 (E : WeierstrassCurve ℚ) (n : ℕ) : ℂ :=
  LSeries.term (fun k : ℕ => (E.LFunction k : ℂ)) 4 n

private theorem norm_term4_le {E : WeierstrassCurve ℚ} {n : ℕ} (hn : n ≠ 0) :
    ‖term4 E n‖ ≤ 1 / (n : ℝ)^2 := by
  rw [LSeries.norm_term_eq, ite_eq_right hn]
  have hnorm : ‖(E.LFunction n : ℂ)‖ ≤ (n : ℝ)^2 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast lFunction_abs_bound E n
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [show (4 : ℂ).re = (4 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    ‖(E.LFunction n : ℂ)‖ / (n : ℝ)^4 ≤ (n : ℝ)^2 / (n : ℝ)^4 :=
      div_le_div_of_nonneg_right hnorm (by positivity)
    _ = 1 / (n : ℝ)^2 := by field_simp

private theorem tail3_sum (E : WeierstrassCurve ℚ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖term4 E (n + 3)‖) ≤
      (1 : ℝ)/2 - 1/(N + 2) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h := norm_term4_le (E := E) (n := N + 3) (by omega)
    have a : 0 < (N : ℝ) + 2 := by positivity
    have b : 0 < (N : ℝ) + 3 := by positivity
    have hc : 1 / ((N : ℝ) + 3)^2 ≤ 1/((N : ℝ) + 2) - 1/((N : ℝ) + 3) := by
      field_simp
      nlinarith
    push_cast at h ⊢
    rw [show (N : ℝ) + 1 + 2 = (N : ℝ) + 3 by ring]
    linarith

theorem norm_sub_one_le (E : WeierstrassCurve ℚ) :
    ‖E.LSeries 4 - 1‖ ≤ (3 : ℝ)/4 := by
  have s : Summable (term4 E) := lSeries_summable_four E
  have htrail : Summable (fun n : ℕ => ‖term4 E (n+2)‖) := (summable_nat_add_iff 2).2 s.norm
  have hthree : (∑' n : ℕ, ‖term4 E (n + 3)‖) ≤ (1 : ℝ)/2 := by
    apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
    intro n
    apply (tail3_sum E n).trans
    have hp : 0 ≤ (1 : ℝ) / (n + 2) := by positivity
    linarith
  have htwo : ‖term4 E 2‖ ≤ (1 : ℝ)/4 := by
    convert norm_term4_le (E := E) (n := 2) (by decide) using 1; norm_num
  have hfirst : E.LFunction 1 = 1 := (ATK.BSDGlobalEuler.lFunction_multiplicative E).map_one
  have hspl := s.sum_add_tsum_nat_add 2
  change (∑ n ∈ Finset.range 2, term4 E n) + (∑' n, term4 E (n+2)) = E.LSeries 4 at hspl
  have hhead : (∑ n ∈ Finset.range 2, term4 E n) = 1 := by
    simp [Finset.sum_range_succ, LSeries.term, hfirst]
  rw [hhead] at hspl
  have hnormsplit := htrail.sum_add_tsum_nat_add 1
  change (∑ n ∈ Finset.range 1, ‖term4 E (n+2)‖) + (∑' n, ‖term4 E (n+1+2)‖) =
    (∑' n, ‖term4 E (n+2)‖) at hnormsplit
  simp only [Finset.sum_range_one, zero_add, Nat.add_assoc] at hnormsplit
  rw [← hspl, add_comm, add_sub_cancel_right]
  apply (norm_tsum_le_tsum_norm htrail).trans
  rw [← hnormsplit]
  linarith

theorem norm_lseries_four_ge (E : WeierstrassCurve ℚ) :
    (1 : ℝ)/4 ≤ ‖E.LSeries 4‖ := by
  have h : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - E.LSeries 4‖ + ‖E.LSeries 4‖ := by
    convert norm_add_le ((1 : ℂ) - E.LSeries 4) (E.LSeries 4) using 1; simp
  rw [norm_sub_rev, norm_one] at h
  linarith [norm_sub_one_le E]

/-- The estimate survives transport to any actual entire continuation. -/
theorem norm_continuation_four_ge {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : ATK.LigacaoBSD.Continuacao E F) : (1 : ℝ)/4 ≤ ‖F 4‖ := by
  rw [hF.2 4 (by norm_num)]
  exact norm_lseries_four_ge E

#print axioms norm_continuation_four_ge
#print axioms norm_sub_one_le
#print axioms norm_lseries_four_ge
end ATK.BSDLValueFour
