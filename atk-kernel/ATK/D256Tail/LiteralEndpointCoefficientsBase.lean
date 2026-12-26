import ATK.D256Tail.GridRowCompute
open Finset
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def fPC (h k : ℕ) : ℤ := 2*(h:ℤ)+2*(k:ℤ)-3
def fE2 (h k : ℕ) : ℤ := (h*k:ℕ)
def fE1 (h k : ℕ) : ℤ := JC h k (h*k-1)
def fE0 (h k : ℕ) : ℤ := JD h k (h*k-1)
def endpointRow (k : ℕ) (r : List ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (rowDot (fun h => fPC h k) r 1, rowDot (fun h => fE2 h k) r 1,
   rowDot (fun h => fE1 h k) r 1, rowDot (fun h => fE0 h k) r 1)
theorem endpointDot_actual (f : ℕ → ℕ → ℤ) (k : ℕ) (r : List ℤ)
    (hr : r=List.ofFn (fun i : Fin 256 => computeW (i.val+1) k)) :
    rowDot (fun h => f h k) r 1 =
    ∑ h ∈ Finset.range 256, shortWInt (h+1) k * f (h+1) k := by
  rw [hr,rowDot_ofFn,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [computeW_eq,Nat.add_comm]
end ATK.D256Tail.Scaled.LiteralRows
