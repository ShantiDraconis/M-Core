import ATK.D256Tail.FactorPrefix
open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail.Scaled
set_option maxHeartbeats 0

def primRow (e b : ℕ) (data : List IV) (a : ℕ) : IV :=
  data.getD a (primLookup e a b)

theorem primRow_eq (e b : ℕ) (data : List IV)
    (h : data = List.ofFn (fun i : Fin (b+1) => primLookup e i.val b)) (a : ℕ) :
    primRow e b data a = primLookup e a b := by
  unfold primRow
  rw [h]
  by_cases ha : a<b+1
  · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha)]
    rw [List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa only [List.length_ofFn] using Nat.le_of_not_gt ha)]

theorem primRow_correct (e b : ℕ) (hb : 0<b) (data : List IV)
    (h : data = List.ofFn (fun i : Fin (b+1) => primLookup e i.val b)) (a : ℕ) :
     mem precision (momentPrimitive e 60 ((a:ℝ)/b)) (primRow e b data a) := by
  rw [primRow_eq e b data h a]
  exact primLookup_correct e a b hb

/-- Pair evaluation using factorized prefix (only log n ≤512 for h,k ≤256)
and any certified finite primitive cache. -/
def factorPair (F : ℕ → ℕ → ℕ → IV) (h k : ℕ) : IV :=
  add (factorPrefix h k) (Cached.tailPair (Cached.primReduced F) h k)

theorem factorPair_correct (F : ℕ → ℕ → ℕ → IV)
    (hF : ∀ e a b : ℕ, 0<b → mem precision (momentPrimitive e 60 ((a:ℝ)/b)) (F e a b))
    (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    mem precision (gramApprox h k (h*k)) (factorPair F h k) := by
  unfold gramApprox factorPair
  push_cast
  rw [mul_add]
  exact mem_add (factorPrefix_correct h k hh hk)
    (Cached.tailPair_correct (Cached.primReduced F) (Cached.primReduced_correct F hF) h k hh hk)

#print axioms primRow_correct
#print axioms factorPair_correct
end ATK.D256Tail.Scaled
