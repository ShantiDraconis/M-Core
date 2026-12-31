import ATK.D256Tail.LiteralWCheck12
import ATK.D256Tail.LiteralGridCheck12
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block12 (k : ℕ) (hl : 193≤k) (hu : k≤208) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow193_compute,grid1_from_row 193 wRow193 wRow193_compute]
  · rw [Arow194_compute,grid1_from_row 194 wRow194 wRow194_compute]
  · rw [Arow195_compute,grid1_from_row 195 wRow195 wRow195_compute]
  · rw [Arow196_compute,grid1_from_row 196 wRow196 wRow196_compute]
  · rw [Arow197_compute,grid1_from_row 197 wRow197 wRow197_compute]
  · rw [Arow198_compute,grid1_from_row 198 wRow198 wRow198_compute]
  · rw [Arow199_compute,grid1_from_row 199 wRow199 wRow199_compute]
  · rw [Arow200_compute,grid1_from_row 200 wRow200 wRow200_compute]
  · rw [Arow201_compute,grid1_from_row 201 wRow201 wRow201_compute]
  · rw [Arow202_compute,grid1_from_row 202 wRow202 wRow202_compute]
  · rw [Arow203_compute,grid1_from_row 203 wRow203 wRow203_compute]
  · rw [Arow204_compute,grid1_from_row 204 wRow204 wRow204_compute]
  · rw [Arow205_compute,grid1_from_row 205 wRow205 wRow205_compute]
  · rw [Arow206_compute,grid1_from_row 206 wRow206 wRow206_compute]
  · rw [Arow207_compute,grid1_from_row 207 wRow207 wRow207_compute]
  · rw [Arow208_compute,grid1_from_row 208 wRow208 wRow208_compute]
theorem Bbase_eq_block12 (k a : ℕ) (hl : 193≤k) (hu : k≤208) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow193.getD a (grid0Int 193 a)=_
    rw [Brow193_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 193 a wRow193 wRow193_compute
  · change bRow194.getD a (grid0Int 194 a)=_
    rw [Brow194_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 194 a wRow194 wRow194_compute
  · change bRow195.getD a (grid0Int 195 a)=_
    rw [Brow195_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 195 a wRow195 wRow195_compute
  · change bRow196.getD a (grid0Int 196 a)=_
    rw [Brow196_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 196 a wRow196 wRow196_compute
  · change bRow197.getD a (grid0Int 197 a)=_
    rw [Brow197_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 197 a wRow197 wRow197_compute
  · change bRow198.getD a (grid0Int 198 a)=_
    rw [Brow198_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 198 a wRow198 wRow198_compute
  · change bRow199.getD a (grid0Int 199 a)=_
    rw [Brow199_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 199 a wRow199 wRow199_compute
  · change bRow200.getD a (grid0Int 200 a)=_
    rw [Brow200_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 200 a wRow200 wRow200_compute
  · change bRow201.getD a (grid0Int 201 a)=_
    rw [Brow201_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 201 a wRow201 wRow201_compute
  · change bRow202.getD a (grid0Int 202 a)=_
    rw [Brow202_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 202 a wRow202 wRow202_compute
  · change bRow203.getD a (grid0Int 203 a)=_
    rw [Brow203_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 203 a wRow203 wRow203_compute
  · change bRow204.getD a (grid0Int 204 a)=_
    rw [Brow204_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 204 a wRow204 wRow204_compute
  · change bRow205.getD a (grid0Int 205 a)=_
    rw [Brow205_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 205 a wRow205 wRow205_compute
  · change bRow206.getD a (grid0Int 206 a)=_
    rw [Brow206_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 206 a wRow206 wRow206_compute
  · change bRow207.getD a (grid0Int 207 a)=_
    rw [Brow207_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 207 a wRow207 wRow207_compute
  · change bRow208.getD a (grid0Int 208 a)=_
    rw [Brow208_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 208 a wRow208 wRow208_compute
#print axioms Adata_eq_block12
#print axioms Bbase_eq_block12
end ATK.D256Tail.Scaled.LiteralRows
