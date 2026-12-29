import ATK.D256Tail.LiteralWCheck15
import ATK.D256Tail.LiteralGridCheck15
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block15 (k : ℕ) (hl : 241≤k) (hu : k≤256) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow241_compute,grid1_from_row 241 wRow241 wRow241_compute]
  · rw [Arow242_compute,grid1_from_row 242 wRow242 wRow242_compute]
  · rw [Arow243_compute,grid1_from_row 243 wRow243 wRow243_compute]
  · rw [Arow244_compute,grid1_from_row 244 wRow244 wRow244_compute]
  · rw [Arow245_compute,grid1_from_row 245 wRow245 wRow245_compute]
  · rw [Arow246_compute,grid1_from_row 246 wRow246 wRow246_compute]
  · rw [Arow247_compute,grid1_from_row 247 wRow247 wRow247_compute]
  · rw [Arow248_compute,grid1_from_row 248 wRow248 wRow248_compute]
  · rw [Arow249_compute,grid1_from_row 249 wRow249 wRow249_compute]
  · rw [Arow250_compute,grid1_from_row 250 wRow250 wRow250_compute]
  · rw [Arow251_compute,grid1_from_row 251 wRow251 wRow251_compute]
  · rw [Arow252_compute,grid1_from_row 252 wRow252 wRow252_compute]
  · rw [Arow253_compute,grid1_from_row 253 wRow253 wRow253_compute]
  · rw [Arow254_compute,grid1_from_row 254 wRow254 wRow254_compute]
  · rw [Arow255_compute,grid1_from_row 255 wRow255 wRow255_compute]
  · rw [Arow256_compute,grid1_from_row 256 wRow256 wRow256_compute]
theorem Bbase_eq_block15 (k a : ℕ) (hl : 241≤k) (hu : k≤256) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow241.getD a (grid0Int 241 a)=_
    rw [Brow241_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 241 a wRow241 wRow241_compute
  · change bRow242.getD a (grid0Int 242 a)=_
    rw [Brow242_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 242 a wRow242 wRow242_compute
  · change bRow243.getD a (grid0Int 243 a)=_
    rw [Brow243_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 243 a wRow243 wRow243_compute
  · change bRow244.getD a (grid0Int 244 a)=_
    rw [Brow244_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 244 a wRow244 wRow244_compute
  · change bRow245.getD a (grid0Int 245 a)=_
    rw [Brow245_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 245 a wRow245 wRow245_compute
  · change bRow246.getD a (grid0Int 246 a)=_
    rw [Brow246_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 246 a wRow246 wRow246_compute
  · change bRow247.getD a (grid0Int 247 a)=_
    rw [Brow247_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 247 a wRow247 wRow247_compute
  · change bRow248.getD a (grid0Int 248 a)=_
    rw [Brow248_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 248 a wRow248 wRow248_compute
  · change bRow249.getD a (grid0Int 249 a)=_
    rw [Brow249_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 249 a wRow249 wRow249_compute
  · change bRow250.getD a (grid0Int 250 a)=_
    rw [Brow250_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 250 a wRow250 wRow250_compute
  · change bRow251.getD a (grid0Int 251 a)=_
    rw [Brow251_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 251 a wRow251 wRow251_compute
  · change bRow252.getD a (grid0Int 252 a)=_
    rw [Brow252_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 252 a wRow252 wRow252_compute
  · change bRow253.getD a (grid0Int 253 a)=_
    rw [Brow253_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 253 a wRow253 wRow253_compute
  · change bRow254.getD a (grid0Int 254 a)=_
    rw [Brow254_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 254 a wRow254 wRow254_compute
  · change bRow255.getD a (grid0Int 255 a)=_
    rw [Brow255_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 255 a wRow255 wRow255_compute
  · change bRow256.getD a (grid0Int 256 a)=_
    rw [Brow256_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 256 a wRow256 wRow256_compute
#print axioms Adata_eq_block15
#print axioms Bbase_eq_block15
end ATK.D256Tail.Scaled.LiteralRows
