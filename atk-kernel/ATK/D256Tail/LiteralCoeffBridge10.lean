import ATK.D256Tail.LiteralWCheck10
import ATK.D256Tail.LiteralGridCheck10
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block10 (k : ℕ) (hl : 161≤k) (hu : k≤176) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow161_compute,grid1_from_row 161 wRow161 wRow161_compute]
  · rw [Arow162_compute,grid1_from_row 162 wRow162 wRow162_compute]
  · rw [Arow163_compute,grid1_from_row 163 wRow163 wRow163_compute]
  · rw [Arow164_compute,grid1_from_row 164 wRow164 wRow164_compute]
  · rw [Arow165_compute,grid1_from_row 165 wRow165 wRow165_compute]
  · rw [Arow166_compute,grid1_from_row 166 wRow166 wRow166_compute]
  · rw [Arow167_compute,grid1_from_row 167 wRow167 wRow167_compute]
  · rw [Arow168_compute,grid1_from_row 168 wRow168 wRow168_compute]
  · rw [Arow169_compute,grid1_from_row 169 wRow169 wRow169_compute]
  · rw [Arow170_compute,grid1_from_row 170 wRow170 wRow170_compute]
  · rw [Arow171_compute,grid1_from_row 171 wRow171 wRow171_compute]
  · rw [Arow172_compute,grid1_from_row 172 wRow172 wRow172_compute]
  · rw [Arow173_compute,grid1_from_row 173 wRow173 wRow173_compute]
  · rw [Arow174_compute,grid1_from_row 174 wRow174 wRow174_compute]
  · rw [Arow175_compute,grid1_from_row 175 wRow175 wRow175_compute]
  · rw [Arow176_compute,grid1_from_row 176 wRow176 wRow176_compute]
theorem Bbase_eq_block10 (k a : ℕ) (hl : 161≤k) (hu : k≤176) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow161.getD a (grid0Int 161 a)=_
    rw [Brow161_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 161 a wRow161 wRow161_compute
  · change bRow162.getD a (grid0Int 162 a)=_
    rw [Brow162_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 162 a wRow162 wRow162_compute
  · change bRow163.getD a (grid0Int 163 a)=_
    rw [Brow163_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 163 a wRow163 wRow163_compute
  · change bRow164.getD a (grid0Int 164 a)=_
    rw [Brow164_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 164 a wRow164 wRow164_compute
  · change bRow165.getD a (grid0Int 165 a)=_
    rw [Brow165_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 165 a wRow165 wRow165_compute
  · change bRow166.getD a (grid0Int 166 a)=_
    rw [Brow166_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 166 a wRow166 wRow166_compute
  · change bRow167.getD a (grid0Int 167 a)=_
    rw [Brow167_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 167 a wRow167 wRow167_compute
  · change bRow168.getD a (grid0Int 168 a)=_
    rw [Brow168_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 168 a wRow168 wRow168_compute
  · change bRow169.getD a (grid0Int 169 a)=_
    rw [Brow169_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 169 a wRow169 wRow169_compute
  · change bRow170.getD a (grid0Int 170 a)=_
    rw [Brow170_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 170 a wRow170 wRow170_compute
  · change bRow171.getD a (grid0Int 171 a)=_
    rw [Brow171_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 171 a wRow171 wRow171_compute
  · change bRow172.getD a (grid0Int 172 a)=_
    rw [Brow172_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 172 a wRow172 wRow172_compute
  · change bRow173.getD a (grid0Int 173 a)=_
    rw [Brow173_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 173 a wRow173 wRow173_compute
  · change bRow174.getD a (grid0Int 174 a)=_
    rw [Brow174_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 174 a wRow174 wRow174_compute
  · change bRow175.getD a (grid0Int 175 a)=_
    rw [Brow175_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 175 a wRow175 wRow175_compute
  · change bRow176.getD a (grid0Int 176 a)=_
    rw [Brow176_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 176 a wRow176 wRow176_compute
#print axioms Adata_eq_block10
#print axioms Bbase_eq_block10
end ATK.D256Tail.Scaled.LiteralRows
