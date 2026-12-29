import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Zip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Source slices: Universe00/Core/Vector.lean and Aggregation.lean.
   The vector records numerical errors; zero scores do not prove external conjectures. -/
structure ErrorVector where
  components : List ℝ
  valid : ∀ e ∈ components, 0 ≤ e ∧ e ≤ 1

namespace ErrorVector
def is_proven (v : ErrorVector) : Prop := ∀ e ∈ v.components, e = 0
end ErrorVector

namespace ErrorAggregation
structure Weights where
  values : List ℝ
  nonneg : ∀ w ∈ values, 0 ≤ w
  sum_one : values.sum = 1

def weightedSum (w e : List ℝ) : ℝ := List.sum (List.zipWith (· * ·) w e)
def aggregateError (w : Weights) (e : ErrorVector) : ℝ :=
  100 * weightedSum w.values e.components

theorem weightedSum_nonneg (w e : List ℝ) (hw : ∀ x ∈ w, 0 ≤ x)
    (he : ∀ x ∈ e, 0 ≤ x) : 0 ≤ weightedSum w e := by
  induction w generalizing e with
  | nil => simp [weightedSum]
  | cons a w ih =>
    cases e with
    | nil => simp [weightedSum]
    | cons b e =>
      have ha := hw a (by simp)
      have hb := he b (by simp)
      have htail := ih e (fun x hx => hw x (by simp [hx])) (fun x hx => he x (by simp [hx]))
      unfold weightedSum at htail ⊢
      simp only [List.zipWith_cons_cons, List.sum_cons]
      exact add_nonneg (mul_nonneg ha hb) htail

theorem weightedSum_le_sum (w e : List ℝ) (hw : ∀ x ∈ w, 0 ≤ x)
    (he : ∀ x ∈ e, x ≤ 1) : weightedSum w e ≤ w.sum := by
  induction w generalizing e with
  | nil => simp [weightedSum]
  | cons a w ih =>
    have ha := hw a (by simp)
    have hw' : ∀ x ∈ w, 0 ≤ x := fun x hx => hw x (by simp [hx])
    cases e with
    | nil =>
      simp [weightedSum]
      exact add_nonneg ha (List.sum_nonneg hw')
    | cons b e =>
      have htail := ih e hw' (fun x hx => he x (by simp [hx]))
      unfold weightedSum at htail ⊢
      simp only [List.zipWith_cons_cons, List.sum_cons]
      exact add_le_add (mul_le_of_le_one_right ha (he b (by simp))) htail

theorem aggregate_nonneg (w : Weights) (e : ErrorVector) :
    0 ≤ aggregateError w e :=
  mul_nonneg (by norm_num) (weightedSum_nonneg _ _ w.nonneg (fun x hx => (e.valid x hx).1))

/-- A proof of the original conclusion with no equal-length requirement. -/
theorem aggregate_le_hundred_direct (w : Weights) (e : ErrorVector) :
    aggregateError w e ≤ 100 := by
  have h := weightedSum_le_sum w.values e.components w.nonneg (fun x hx => (e.valid x hx).2)
  rw [w.sum_one] at h
  unfold aggregateError
  linarith

/-- Original consumer replay; the catalogued equality is not needed. -/
theorem aggregate_le_hundred (w : Weights) (e : ErrorVector)
    (h_dim : w.values.length = e.components.length) :
    aggregateError w e ≤ 100 := aggregate_le_hundred_direct w e

theorem weightedSum_zero_of_all_zero (w e : List ℝ) (h : ∀ x ∈ e, x = 0) :
    weightedSum w e = 0 := by
  induction w generalizing e with
  | nil => simp [weightedSum]
  | cons a w ih =>
    cases e with
    | nil => simp [weightedSum]
    | cons b e =>
      have hb := h b (by simp)
      have ht := ih e (fun x hx => h x (by simp [hx]))
      unfold weightedSum at ht ⊢
      simp [List.zipWith_cons_cons,hb,ht]

theorem aggregate_zero_of_proven (w : Weights) (e : ErrorVector) (h : e.is_proven) :
    aggregateError w e = 0 := by
  unfold aggregateError
  rw [weightedSum_zero_of_all_zero _ _ h,mul_zero]

/-- Exact minimal coverage for detecting all nonnegative error components. -/
theorem weightedSum_zero_implies_all_zero (w e : List ℝ)
    (hcover : e.length ≤ w.length)
    (hw : ∀ x ∈ w, 0 < x) (he : ∀ x ∈ e, 0 ≤ x)
    (hz : weightedSum w e = 0) : ∀ x ∈ e, x = 0 := by
  induction w generalizing e with
  | nil =>
    cases e with
    | nil => simp
    | cons b e => simp at hcover
  | cons a w ih =>
    cases e with
    | nil => simp
    | cons b e =>
      have ha := hw a (by simp)
      have hb := he b (by simp)
      have hw' : ∀ x ∈ w, 0 < x := fun x hx => hw x (by simp [hx])
      have he' : ∀ x ∈ e, 0 ≤ x := fun x hx => he x (by simp [hx])
      have ht := weightedSum_nonneg w e (fun x hx => (hw' x hx).le) he'
      have hsplit : weightedSum (a::w) (b::e) = a*b + weightedSum w e := rfl
      rw [hsplit] at hz
      have hprod : 0 ≤ a*b := mul_nonneg ha.le hb
      have hzero : a*b = 0 := by linarith
      have hb0 : b=0 := (mul_eq_zero.mp hzero).resolve_left ha.ne'
      have ht0 : weightedSum w e = 0 := by linarith
      have hlen : e.length ≤ w.length := by simpa using hcover
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb0
      · exact ih e hlen hw' he' ht0 x hx

theorem proven_of_aggregate_zero_corrected (w : Weights) (e : ErrorVector)
    (hcover : e.components.length ≤ w.values.length)
    (h_pos : ∀ w' ∈ w.values, 0 < w') (h : aggregateError w e = 0) :
    e.is_proven := by
  have hz : weightedSum w.values e.components = 0 := by unfold aggregateError at h; linarith
  exact weightedSum_zero_implies_all_zero _ _ hcover h_pos (fun x hx => (e.valid x hx).1) hz

/-- The original converse was false because zipWith discards unpaired errors. -/
theorem uncovered_error_counterexample :
    ∃ (w : Weights) (e : ErrorVector), (∀ x ∈ w.values, 0 < x) ∧
      aggregateError w e = 0 ∧ ¬ e.is_proven := by
  let w : Weights := ⟨[1],by simp,by simp⟩
  let e : ErrorVector := ⟨[0,1],by simp [and_assoc]⟩
  refine ⟨w,e,?_,?_,?_⟩
  · simp [w]
  · norm_num [aggregateError, weightedSum, w,e]
  · intro h
    have hh := h 1 (by simp [e])
    norm_num at hh

theorem proven_of_aggregate_zero_refuted :
    ¬ ∀ (w : Weights) (e : ErrorVector),
      (∀ x ∈ w.values, 0 < x) → aggregateError w e = 0 → e.is_proven := by
  intro h
  obtain ⟨w,e,hp,h0,hn⟩ := uncovered_error_counterexample
  exact hn (h w e hp h0)

end ErrorAggregation
#print axioms ErrorAggregation.weightedSum_nonneg
#print axioms ErrorAggregation.weightedSum_le_sum
#print axioms ErrorAggregation.aggregate_nonneg
#print axioms ErrorAggregation.aggregate_le_hundred_direct
#print axioms ErrorAggregation.aggregate_le_hundred
#print axioms ErrorAggregation.weightedSum_zero_of_all_zero
#print axioms ErrorAggregation.aggregate_zero_of_proven
#print axioms ErrorAggregation.weightedSum_zero_implies_all_zero
#print axioms ErrorAggregation.proven_of_aggregate_zero_corrected
#print axioms ErrorAggregation.uncovered_error_counterexample
#print axioms ErrorAggregation.proven_of_aggregate_zero_refuted
