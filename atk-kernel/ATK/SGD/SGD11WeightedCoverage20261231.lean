import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace SGD11

/-- Bounded residual transform; no scalar zero is used as a statement about
unobserved coordinates. The parameter r is a nonnegative scalar projection. -/
noncomputable def residualWeight (q r : ℝ) : ℝ := q * (r / (1+r))

theorem residualWeight_nonneg (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ residualWeight q r := by
  unfold residualWeight
  exact mul_nonneg hq (div_nonneg hr (by linarith))

theorem residualWeight_threshold (q r t : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ht : 0 < t) (h : t ≤ r) :
    residualWeight q t ≤ residualWeight q r := by
  unfold residualWeight
  apply mul_le_mul_of_nonneg_left _ hq
  apply (div_le_div_iff₀ (by linarith : 0 < 1+t) (by linarith : 0 < 1+r)).2
  nlinarith

/-- Every observed large residual has a quantitative contribution. -/
theorem finite_threshold_mass {ι : Type*} (s : Finset ι) (q r : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i) (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ s, if t ≤ r i then residualWeight (q i) t else 0) ≤
      ∑ i ∈ s, residualWeight (q i) (r i) := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  split
  · exact residualWeight_threshold _ _ _ (hq i) (hr i) ht (by assumption)
  · exact residualWeight_nonneg _ _ (hq i) (hr i)

/-- The complementary upper bound retains both sides of the threshold split. -/
theorem finite_threshold_upper {ι : Type*} (s : Finset ι) (q r : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i) (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ s, residualWeight (q i) (r i)) ≤
      ∑ i ∈ s, if t < r i then q i else residualWeight (q i) t := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  split
  · unfold residualWeight
    calc
      q i * (r i / (1 + r i)) ≤ q i * 1 := by
        apply mul_le_mul_of_nonneg_left _ (hq i)
        exact (div_le_iff₀ (by linarith [hr i] : 0 < 1 + r i)).2 (by linarith)
      _ = q i := mul_one _
  · rename_i hn
    unfold residualWeight
    apply mul_le_mul_of_nonneg_left _ (hq i)
    apply (div_le_div_iff₀ (by linarith [hr i] : 0 < 1 + r i) (by linarith : 0 < 1+t)).2
    have hrt : r i ≤ t := le_of_not_gt hn
    nlinarith

/-- A uniform positive floor on weights is precisely the extra estimate used
to infer threshold exclusion from a small aggregate. -/
theorem finite_exclusion {ι : Type*} (s : Finset ι) (q r : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i) (w t : ℝ)
    (hw : 0 < w) (ht : 0 < t) (hfloor : ∀ i ∈ s, w ≤ q i)
    (hbudget : (∑ i ∈ s, residualWeight (q i) (r i)) < residualWeight w t) :
    ∀ i ∈ s, r i < t := by
  classical
  intro i hi
  by_contra! hn
  have h1 := residualWeight_threshold (q i) (r i) t (hq i) (hr i) ht hn
  have h2 : residualWeight w t ≤ residualWeight (q i) t := by
    unfold residualWeight
    exact mul_le_mul_of_nonneg_right (hfloor i hi) (div_nonneg ht.le (by linarith))
  have h3 : residualWeight (q i) (r i) ≤ ∑ j ∈ s, residualWeight (q j) (r j) :=
    Finset.single_le_sum (f := fun j => residualWeight (q j) (r j))
      (fun j _ => residualWeight_nonneg _ _ (hq j) (hr j)) hi
  exact (not_lt_of_ge (h2.trans (h1.trans h3))) hbudget

/-- Explicit drifting-index obstruction: positive weights alone do not
exclude a unit residual even with an arbitrarily small weighted observation. -/
theorem small_weight_does_not_exclude (ε : ℝ) (hε : 0 < ε) :
    ∃ (q r : ℝ), 0 < q ∧ r = 1 ∧ residualWeight q r < ε := by
  refine ⟨ε, 1, hε, rfl, ?_⟩
  unfold residualWeight
  norm_num
  linarith

/-- Fixed weights, growing domains: one undisposed unit residual remains at
the newest index. The weighted energy nevertheless has this exact value.
This is an obstruction to any unguarded inference of uniform closure. -/
theorem moving_unit_residual_exact (n : ℕ) :
    (∑ i ∈ Finset.range (n+1),
      residualWeight (1 / ((i : ℝ)+1)^2) (if i = n then 1 else 0)) =
      1 / (2 * ((n : ℝ)+1)^2) := by
  classical
  rw [Finset.sum_eq_single n]
  · simp only [residualWeight, if_true, eq_self_iff_true]
    have hn : 0 < (n : ℝ)+1 := by positivity
    field_simp <;> norm_num
  · intro b hb hbn
    simp [hbn, residualWeight]
  · simp

#print axioms residualWeight_nonneg
#print axioms residualWeight_threshold
#print axioms finite_threshold_mass
#print axioms finite_threshold_upper
#print axioms finite_exclusion
#print axioms small_weight_does_not_exclude
#print axioms moving_unit_residual_exact
end SGD11
