import ATK.D256Tail.FiberIntegerCompute
import ATK.D256Tail.GridCoefficientPeriod
open Finset
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Sequential scan of a row, no repeated list indexing. -/
def rowDot (g : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x::xs, h => x*g h+rowDot g xs (h+1)

theorem rowDot_ofFn (g : ℕ → ℤ) (n start : ℕ) (f : Fin n → ℤ) :
    rowDot g (List.ofFn f) start =
      ∑ i : Fin n, f i*g (start+i.val) := by
  induction n generalizing start with
  | zero => simp [rowDot]
  | succ n ih =>
    rw [List.ofFn_succ,rowDot,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.add_assoc,Nat.add_comm 1]
  
def grid1FromRow (row : List ℤ) : ℤ := rowDot (fun h => (h:ℤ)) row 1

def grid0FromRow (row : List ℤ) (k a : ℕ) : ℤ :=
  rowDot (fun h => (h*a/k:ℕ)) row 1

theorem grid1_from_row (k : ℕ) (row : List ℤ)
    (h : row=List.ofFn (fun i : Fin 256 => computeW (i.val+1) k)) :
    grid1FromRow row=grid1Int k := by
  unfold grid1FromRow grid1Int
  rw [h,rowDot_ofFn,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [computeW_eq,Nat.add_comm]

theorem grid0_from_row (k a : ℕ) (row : List ℤ)
    (h : row=List.ofFn (fun i : Fin 256 => computeW (i.val+1) k)) :
    grid0FromRow row k a=grid0Int k a := by
  unfold grid0FromRow grid0Int
  rw [h,rowDot_ofFn,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [computeW_eq,Nat.add_comm]

#print axioms grid1_from_row
#print axioms grid0_from_row
end ATK.D256Tail.Scaled.LiteralRows
