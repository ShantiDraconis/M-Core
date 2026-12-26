import ATK.ZeroClasses.RiemannVonMangoldt
open Filter Set Topology
open scoped Real
namespace ATK.Round17
open ATK.ZeroClasses.RvM
open ATK.FechamentoO1 (N)

/-- Exact strengthening of the consumer rvm_nao_ordenada:
the same quantitative statement for every T ≥ 4, no NaoOrdenada hypothesis. -/
theorem row1813_no_order_needed :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 4 ≤ T →
      |(N T : ℝ) - m T| ≤ C * Real.log T := by
  obtain ⟨C, hC⟩ := riemannVonMangoldt
  refine ⟨max C 0, le_max_right _ _, fun T hT => ?_⟩
  exact (hC T (by linarith)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg (by linarith)))

/-- The original consumer is recovered directly from the strengthened theorem. -/
theorem row1813_original_consumer :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 4 ≤ T → NaoOrdenada T →
      |(N T : ℝ) - m T| ≤ C * Real.log T := by
  obtain ⟨C, hc, h⟩ := row1813_no_order_needed
  exact ⟨C, hc, fun T hT _ => h T hT⟩

/-- Regular heights can be chosen in every unit interval above any positive height. -/
theorem regularHeight_cofinal (t : ℝ) :
    ∃ u : ℝ, t ≤ u ∧ NaoOrdenada u := by
  let a := max t 1
  obtain ⟨u, hu, hno⟩ := existe_nao_ordenada
      (a := a) (b := a + 1) (by dsimp [a]; positivity) (by linarith)
  exact ⟨u, (le_max_left _ _).trans hu.1.le, hno⟩

/-- Unconditional growth of the *multiplicity-weighted* count, not the distinct count. -/
theorem weighted_count_growth : Tendsto (fun T : ℝ => (N T : ℝ) / T) atTop atTop := by
  obtain ⟨C, hC0, hC⟩ := row1813_no_order_needed
  have hp : 0 < 2 * Real.pi := by positivity
  have hlog : Tendsto (fun T : ℝ => Real.log (T / (2 * Real.pi))) atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact tendsto_id.atTop_div_const hp
  have hmain : Tendsto (fun T : ℝ =>
      Real.log (T / (2 * Real.pi)) / (2 * Real.pi) - (1 / (2 * Real.pi) + C)) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / (2 * Real.pi) + C)) (hlog.atTop_div_const hp)
  apply tendsto_atTop_mono' atTop _ hmain
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
  have ht : 0 < T := by linarith
  have hb := (abs_le.mp (hC T hT)).1
  have hl : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos ht]
  have hh : C * Real.log T ≤ C * T := mul_le_mul_of_nonneg_left hl hC0
  have he : m T / T = Real.log (T / (2 * Real.pi)) / (2 * Real.pi) - 1 / (2 * Real.pi) := by
    unfold m
    field_simp
  have hd : (m T - C * T) / T ≤ (N T : ℝ) / T :=
    div_le_div_of_nonneg_right (by linarith) ht.le
  rw [sub_div, he, mul_div_cancel_right₀ _ ht.ne'] at hd
  linarith
end ATK.Round17
#print axioms ATK.Round17.row1813_no_order_needed
#print axioms ATK.Round17.row1813_original_consumer
#print axioms ATK.Round17.regularHeight_cofinal
#print axioms ATK.Round17.weighted_count_growth
