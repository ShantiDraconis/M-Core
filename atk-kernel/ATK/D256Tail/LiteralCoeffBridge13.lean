import ATK.D256Tail.LiteralWCheck13
import ATK.D256Tail.LiteralGridCheck13
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block13 (k : ℕ) (hl : 209≤k) (hu : k≤224) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow209_compute,grid1_from_row 209 wRow209 wRow209_compute]
  · rw [Arow210_compute,grid1_from_row 210 wRow210 wRow210_compute]
  · rw [Arow211_compute,grid1_from_row 211 wRow211 wRow211_compute]
  · rw [Arow212_compute,grid1_from_row 212 wRow212 wRow212_compute]
  · rw [Arow213_compute,grid1_from_row 213 wRow213 wRow213_compute]
  · rw [Arow214_compute,grid1_from_row 214 wRow214 wRow214_compute]
  · rw [Arow215_compute,grid1_from_row 215 wRow215 wRow215_compute]
  · rw [Arow216_compute,grid1_from_row 216 wRow216 wRow216_compute]
  · rw [Arow217_compute,grid1_from_row 217 wRow217 wRow217_compute]
  · rw [Arow218_compute,grid1_from_row 218 wRow218 wRow218_compute]
  · rw [Arow219_compute,grid1_from_row 219 wRow219 wRow219_compute]
  · rw [Arow220_compute,grid1_from_row 220 wRow220 wRow220_compute]
  · rw [Arow221_compute,grid1_from_row 221 wRow221 wRow221_compute]
  · rw [Arow222_compute,grid1_from_row 222 wRow222 wRow222_compute]
  · rw [Arow223_compute,grid1_from_row 223 wRow223 wRow223_compute]
  · rw [Arow224_compute,grid1_from_row 224 wRow224 wRow224_compute]
theorem Bbase_eq_block13 (k a : ℕ) (hl : 209≤k) (hu : k≤224) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow209.getD a (grid0Int 209 a)=_
    rw [Brow209_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 209 a wRow209 wRow209_compute
  · change bRow210.getD a (grid0Int 210 a)=_
    rw [Brow210_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 210 a wRow210 wRow210_compute
  · change bRow211.getD a (grid0Int 211 a)=_
    rw [Brow211_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 211 a wRow211 wRow211_compute
  · change bRow212.getD a (grid0Int 212 a)=_
    rw [Brow212_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 212 a wRow212 wRow212_compute
  · change bRow213.getD a (grid0Int 213 a)=_
    rw [Brow213_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 213 a wRow213 wRow213_compute
  · change bRow214.getD a (grid0Int 214 a)=_
    rw [Brow214_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 214 a wRow214 wRow214_compute
  · change bRow215.getD a (grid0Int 215 a)=_
    rw [Brow215_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 215 a wRow215 wRow215_compute
  · change bRow216.getD a (grid0Int 216 a)=_
    rw [Brow216_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 216 a wRow216 wRow216_compute
  · change bRow217.getD a (grid0Int 217 a)=_
    rw [Brow217_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 217 a wRow217 wRow217_compute
  · change bRow218.getD a (grid0Int 218 a)=_
    rw [Brow218_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 218 a wRow218 wRow218_compute
  · change bRow219.getD a (grid0Int 219 a)=_
    rw [Brow219_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 219 a wRow219 wRow219_compute
  · change bRow220.getD a (grid0Int 220 a)=_
    rw [Brow220_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 220 a wRow220 wRow220_compute
  · change bRow221.getD a (grid0Int 221 a)=_
    rw [Brow221_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 221 a wRow221 wRow221_compute
  · change bRow222.getD a (grid0Int 222 a)=_
    rw [Brow222_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 222 a wRow222 wRow222_compute
  · change bRow223.getD a (grid0Int 223 a)=_
    rw [Brow223_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 223 a wRow223 wRow223_compute
  · change bRow224.getD a (grid0Int 224 a)=_
    rw [Brow224_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 224 a wRow224 wRow224_compute
#print axioms Adata_eq_block13
#print axioms Bbase_eq_block13
end ATK.D256Tail.Scaled.LiteralRows
