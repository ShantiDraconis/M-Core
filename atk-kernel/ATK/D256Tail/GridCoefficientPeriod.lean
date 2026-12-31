import ATK.D256Tail.LiteralGroupedData
open Finset
namespace ATK.D256Tail
set_option maxHeartbeats 0

theorem grid0Int_period (k a : ℕ) (hk : 0<k) :
    grid0Int k a = (a/k:ℕ)*grid1Int k+grid0Int k (a%k) := by
  unfold grid0Int grid1Int
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  have e : ((h+1)*a/k:ℕ)= (h+1)*(a/k)+(h+1)*(a%k)/k := by
    have ha : a=k*(a/k)+a%k := (Nat.mod_add_div a k).symm.trans (by rw [add_comm])
    calc
      _ = ((h+1)*(k*(a/k)+a%k))/k := by conv_lhs => rw [ha]
      _ = (k*((h+1)*(a/k))+(h+1)*(a%k))/k := by ring_nf
      _ = _ := by rw [Nat.mul_add_div hk]
  rw [e]
  push_cast
  ring

namespace Scaled.LiteralRows

theorem Adata_eq_of_list
    (h : AdataList = List.ofFn (fun i : Fin 257 => grid1Int i.val)) (k : ℕ) :
    Adata k=grid1Int k := by
  unfold Adata
  rw [h]
  by_cases hk : k<257
  · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hk),List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa only [List.length_ofFn] using Nat.le_of_not_gt hk)]

theorem Bdata_eq_of_base
    (ha : ∀ k, Adata k=grid1Int k)
    (hb : ∀ k a, 0<k → k≤256 → a<k → Bbase k a=grid0Int k a)
    (k a : ℕ) : Bdata k a=grid0Int k a := by
  unfold Bdata
  split
  next h =>
    rw [ha k,hb k _ h.1 h.2 (Nat.mod_lt a h.1),←grid0Int_period k a h.1]
  next => rfl

#print axioms grid0Int_period
#print axioms Bdata_eq_of_base
end Scaled.LiteralRows
end ATK.D256Tail
