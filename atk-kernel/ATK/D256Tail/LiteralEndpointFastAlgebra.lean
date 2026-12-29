import ATK.D256Tail.GridRowCompute
import ATK.D256Tail.LiteralGroupedData
open Finset
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Wtotal : ℤ := sumW (fun _ _ => 1)
def Asum : ℤ := ∑ k ∈ range 256, grid1Int (k+1)
def AkSum : ℤ := ∑ k ∈ range 256, (k+1:ℕ) * grid1Int (k+1)

theorem sumW_add (f g : ℕ → ℕ → ℤ) :
    sumW (fun h k => f h k + g h k) = sumW f + sumW g := by
  unfold sumW
  simp only [mul_add, Finset.sum_add_distrib]

theorem sumW_sub (f g : ℕ → ℕ → ℤ) :
    sumW (fun h k => f h k - g h k) = sumW f - sumW g := by
  unfold sumW
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem sumW_const_mul (a : ℤ) (f : ℕ → ℕ → ℤ) :
    sumW (fun h k => a*f h k) = a * sumW f := by
  unfold sumW
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem sumW_congr (f g : ℕ → ℕ → ℤ)
    (hEq : ∀ h k : ℕ, 0<h → h≤256 → 0<k → k≤256 → f h k = g h k) :
    sumW f = sumW g := by
  unfold sumW
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro k hk
  rw [hEq _ _ (by omega) (by have := mem_range.mp hh; omega) (by omega) (by have := mem_range.mp hk; omega)]

theorem sumW_h : sumW (fun h _ => (h:ℤ)) = Asum := by
  unfold sumW Asum grid1Int
  rw [Finset.sum_comm]

theorem sumW_k : sumW (fun _ k => (k:ℤ)) = Asum := by
  rw [←sumW_h]
  unfold sumW
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro k hk
  rw [shortWInt_symm]

theorem end2_eq_Ak : end2Int = AkSum := by
  unfold end2Int AkSum sumW grid1Int
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  push_cast
  ring

theorem prefixConst_eq : prefixConstInt = 4*Asum-3*Wtotal := by
  unfold prefixConstInt Wtotal
  have h := sumW_sub (fun h k => 2*(h:ℤ)+2*(k:ℤ)) (fun _ _=>3*1)
  simp only [mul_one] at h
  rw [h, sumW_add, sumW_const_mul, sumW_const_mul, sumW_h, sumW_k]
  rw [show sumW (fun _ _ => 3) = 3 * sumW (fun _ _ => 1) from by simpa only [mul_one] using sumW_const_mul 3 (fun _ _ => 1)]
  ring

theorem pred_mul_div_left (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    (h*k-1)/h=k-1 := by
  apply Nat.div_eq_of_lt_le
  · have h1 : h*(k-1) = h*k-h := by
      rw [Nat.mul_sub_left_distrib]; simp
    rw [Nat.mul_comm (k-1) h, h1]
    omega
  · have h2 : k-1+1=k := by omega
    rw [h2, Nat.mul_comm k]
    have : 0<h*k := Nat.mul_pos hh hk
    omega

theorem JC_end_simple (h k : ℕ) (hh:0<h) (hk:0<k) :
    JC h k (h*k-1) = 2*(h:ℤ)*(k:ℤ) - (h:ℤ) - (k:ℤ) := by
  unfold JC
  rw [pred_mul_div_left h k hh hk, Nat.mul_comm h k, pred_mul_div_left k h hk hh]
  push_cast [Nat.cast_sub (show 1≤k by omega), Nat.cast_sub (show 1≤h by omega)]
  ring

theorem JD_end_simple (h k : ℕ) (hh:0<h) (hk:0<k) :
    JD h k (h*k-1) = ((h:ℤ)-1)*((k:ℤ)-1) := by
  unfold JD
  rw [pred_mul_div_left h k hh hk, Nat.mul_comm h k, pred_mul_div_left k h hk hh]
  push_cast [Nat.cast_sub (show 1≤k by omega), Nat.cast_sub (show 1≤h by omega)]
  ring

theorem end1_eq : end1Int = 2*AkSum-2*Asum := by
  unfold end1Int
  rw [sumW_congr _ (fun h k => 2*((h*k:ℕ):ℤ)-(h:ℤ)-(k:ℤ))]
  swap
  · intro h k hh _ hk _
    rw [JC_end_simple h k hh hk]
    push_cast
    ring
  rw [sumW_sub, sumW_sub, sumW_const_mul, sumW_h, sumW_k]
  change 2*end2Int - Asum - Asum = _
  rw [end2_eq_Ak]
  ring

theorem end0_eq : end0Int = AkSum-2*Asum+Wtotal := by
  unfold end0Int Wtotal
  rw [sumW_congr _ (fun h k => ((h*k:ℕ):ℤ)-(h:ℤ)-(k:ℤ)+1)]
  swap
  · intro h k hh _ hk _
    rw [JD_end_simple h k hh hk]
    push_cast
    ring
  rw [sumW_add, sumW_sub, sumW_sub, sumW_h, sumW_k]
  change end2Int - Asum - Asum + _ = _
  rw [end2_eq_Ak]
  ring
end ATK.D256Tail.Scaled.LiteralRows
#print axioms ATK.D256Tail.Scaled.LiteralRows.end2_eq_Ak
#print axioms ATK.D256Tail.Scaled.LiteralRows.prefixConst_eq
#print axioms ATK.D256Tail.Scaled.LiteralRows.end1_eq
#print axioms ATK.D256Tail.Scaled.LiteralRows.end0_eq
