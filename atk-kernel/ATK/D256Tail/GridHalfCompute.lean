import ATK.D256Tail.GridReflection
open Finset
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def totalFromRow (row : List ℤ) : ℤ := rowDot (fun _ => 1) row 1

theorem gridTotal_from_row (k : ℕ) (row : List ℤ)
    (h : row=List.ofFn (fun i : Fin 256 => computeW (i.val+1) k)) :
    totalFromRow row=gridTotalInt k := by
  unfold totalFromRow gridTotalInt
  rw [h,rowDot_ofFn,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [computeW_eq,mul_one]

theorem browFromHalf (k : ℕ) (hk : 0<k) (row wrow : List ℤ)
    (hW : wrow=List.ofFn (fun i : Fin 256 => computeW (i.val+1) k))
    (hLen : row.length=k)
    (hHalf : row.take (k/2+1)=List.ofFn (fun i : Fin (k/2+1) => grid0FromRow wrow k i.val))
    (hReflect : ∀ a : Fin k, k/2<a.val →
       row.getD a.val 0+row.getD (k-a.val) 0=grid1FromRow wrow-totalFromRow wrow) :
    row=List.ofFn (fun i : Fin k => grid0FromRow wrow k i.val) := by
  have hsmall (a : ℕ) (ha : a<k) (ha' : a≤k/2) :
    row.getD a 0=grid0FromRow wrow k a := by
    have hget : (row.take (k/2+1)).getD a 0 = row.getD a 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hLen]; omega),
        List.getD_eq_getElem _ _ (by omega),List.getElem_take]
    rw [hHalf,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using Nat.lt_succ_of_le ha'),List.getElem_ofFn] at hget
    exact hget.symm
  apply List.ext_getElem
  · simpa using hLen
  · intro a ha hb
    rw [List.getElem_ofFn,←List.getD_eq_getElem _ 0 ha]
    have hak : a<k := by simpa [hLen] using ha
    by_cases hle : a≤k/2
    · exact hsmall a hak hle
    · have hka : k-a<k := by omega
      have hka' : k-a≤k/2 := by omega
      have H := hReflect ⟨a,hak⟩ (by change k/2<a; omega)
      dsimp only at H
      have HH := grid0Int_reflect k a (by omega) hak
      rw [hsmall (k-a) hka hka',grid0_from_row k (k-a) wrow hW,
        grid1_from_row k wrow hW,gridTotal_from_row k wrow hW] at H
      rw [grid0_from_row k a wrow hW]
      omega

#print axioms browFromHalf
end ATK.D256Tail.Scaled.LiteralRows
