import ATK.D256Tail.LiteralWCheck14
import ATK.D256Tail.LiteralGridCheck14
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block14 (k : ℕ) (hl : 225≤k) (hu : k≤240) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow225_compute,grid1_from_row 225 wRow225 wRow225_compute]
  · rw [Arow226_compute,grid1_from_row 226 wRow226 wRow226_compute]
  · rw [Arow227_compute,grid1_from_row 227 wRow227 wRow227_compute]
  · rw [Arow228_compute,grid1_from_row 228 wRow228 wRow228_compute]
  · rw [Arow229_compute,grid1_from_row 229 wRow229 wRow229_compute]
  · rw [Arow230_compute,grid1_from_row 230 wRow230 wRow230_compute]
  · rw [Arow231_compute,grid1_from_row 231 wRow231 wRow231_compute]
  · rw [Arow232_compute,grid1_from_row 232 wRow232 wRow232_compute]
  · rw [Arow233_compute,grid1_from_row 233 wRow233 wRow233_compute]
  · rw [Arow234_compute,grid1_from_row 234 wRow234 wRow234_compute]
  · rw [Arow235_compute,grid1_from_row 235 wRow235 wRow235_compute]
  · rw [Arow236_compute,grid1_from_row 236 wRow236 wRow236_compute]
  · rw [Arow237_compute,grid1_from_row 237 wRow237 wRow237_compute]
  · rw [Arow238_compute,grid1_from_row 238 wRow238 wRow238_compute]
  · rw [Arow239_compute,grid1_from_row 239 wRow239 wRow239_compute]
  · rw [Arow240_compute,grid1_from_row 240 wRow240 wRow240_compute]
theorem Bbase_eq_block14 (k a : ℕ) (hl : 225≤k) (hu : k≤240) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow225.getD a (grid0Int 225 a)=_
    rw [Brow225_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 225 a wRow225 wRow225_compute
  · change bRow226.getD a (grid0Int 226 a)=_
    rw [Brow226_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 226 a wRow226 wRow226_compute
  · change bRow227.getD a (grid0Int 227 a)=_
    rw [Brow227_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 227 a wRow227 wRow227_compute
  · change bRow228.getD a (grid0Int 228 a)=_
    rw [Brow228_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 228 a wRow228 wRow228_compute
  · change bRow229.getD a (grid0Int 229 a)=_
    rw [Brow229_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 229 a wRow229 wRow229_compute
  · change bRow230.getD a (grid0Int 230 a)=_
    rw [Brow230_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 230 a wRow230 wRow230_compute
  · change bRow231.getD a (grid0Int 231 a)=_
    rw [Brow231_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 231 a wRow231 wRow231_compute
  · change bRow232.getD a (grid0Int 232 a)=_
    rw [Brow232_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 232 a wRow232 wRow232_compute
  · change bRow233.getD a (grid0Int 233 a)=_
    rw [Brow233_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 233 a wRow233 wRow233_compute
  · change bRow234.getD a (grid0Int 234 a)=_
    rw [Brow234_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 234 a wRow234 wRow234_compute
  · change bRow235.getD a (grid0Int 235 a)=_
    rw [Brow235_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 235 a wRow235 wRow235_compute
  · change bRow236.getD a (grid0Int 236 a)=_
    rw [Brow236_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 236 a wRow236 wRow236_compute
  · change bRow237.getD a (grid0Int 237 a)=_
    rw [Brow237_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 237 a wRow237 wRow237_compute
  · change bRow238.getD a (grid0Int 238 a)=_
    rw [Brow238_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 238 a wRow238 wRow238_compute
  · change bRow239.getD a (grid0Int 239 a)=_
    rw [Brow239_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 239 a wRow239 wRow239_compute
  · change bRow240.getD a (grid0Int 240 a)=_
    rw [Brow240_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 240 a wRow240 wRow240_compute
#print axioms Adata_eq_block14
#print axioms Bbase_eq_block14
end ATK.D256Tail.Scaled.LiteralRows
