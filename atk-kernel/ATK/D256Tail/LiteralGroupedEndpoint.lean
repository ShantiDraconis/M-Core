import ATK.D256Tail.LiteralGroupedData
open Finset
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem hi_add (a b : IV) : (add a b).hi = a.hi + b.hi := rfl
theorem hi_isum (f : ℕ → IV) (n : ℕ) : (isum f n).hi = ∑ j ∈ range n, (f j).hi := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum, hi_add, ih, sum_range_succ]
theorem endpoint_hi : (groupedEndpointFixed PCdata E2data E1data E0data).hi = -536247293530989678560509548170 := by decide +kernel
end ATK.D256Tail.Scaled.LiteralRows
#print axioms ATK.D256Tail.Scaled.LiteralRows.endpoint_hi
