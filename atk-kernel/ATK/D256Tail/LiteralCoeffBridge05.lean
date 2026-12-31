import ATK.D256Tail.LiteralWCheck05
import ATK.D256Tail.LiteralGridCheck05
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block05 (k : ℕ) (hl : 81≤k) (hu : k≤96) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow081_compute,grid1_from_row 81 wRow081 wRow081_compute]
  · rw [Arow082_compute,grid1_from_row 82 wRow082 wRow082_compute]
  · rw [Arow083_compute,grid1_from_row 83 wRow083 wRow083_compute]
  · rw [Arow084_compute,grid1_from_row 84 wRow084 wRow084_compute]
  · rw [Arow085_compute,grid1_from_row 85 wRow085 wRow085_compute]
  · rw [Arow086_compute,grid1_from_row 86 wRow086 wRow086_compute]
  · rw [Arow087_compute,grid1_from_row 87 wRow087 wRow087_compute]
  · rw [Arow088_compute,grid1_from_row 88 wRow088 wRow088_compute]
  · rw [Arow089_compute,grid1_from_row 89 wRow089 wRow089_compute]
  · rw [Arow090_compute,grid1_from_row 90 wRow090 wRow090_compute]
  · rw [Arow091_compute,grid1_from_row 91 wRow091 wRow091_compute]
  · rw [Arow092_compute,grid1_from_row 92 wRow092 wRow092_compute]
  · rw [Arow093_compute,grid1_from_row 93 wRow093 wRow093_compute]
  · rw [Arow094_compute,grid1_from_row 94 wRow094 wRow094_compute]
  · rw [Arow095_compute,grid1_from_row 95 wRow095 wRow095_compute]
  · rw [Arow096_compute,grid1_from_row 96 wRow096 wRow096_compute]
theorem Bbase_eq_block05 (k a : ℕ) (hl : 81≤k) (hu : k≤96) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow081.getD a (grid0Int 81 a)=_
    rw [Brow081_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 81 a wRow081 wRow081_compute
  · change bRow082.getD a (grid0Int 82 a)=_
    rw [Brow082_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 82 a wRow082 wRow082_compute
  · change bRow083.getD a (grid0Int 83 a)=_
    rw [Brow083_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 83 a wRow083 wRow083_compute
  · change bRow084.getD a (grid0Int 84 a)=_
    rw [Brow084_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 84 a wRow084 wRow084_compute
  · change bRow085.getD a (grid0Int 85 a)=_
    rw [Brow085_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 85 a wRow085 wRow085_compute
  · change bRow086.getD a (grid0Int 86 a)=_
    rw [Brow086_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 86 a wRow086 wRow086_compute
  · change bRow087.getD a (grid0Int 87 a)=_
    rw [Brow087_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 87 a wRow087 wRow087_compute
  · change bRow088.getD a (grid0Int 88 a)=_
    rw [Brow088_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 88 a wRow088 wRow088_compute
  · change bRow089.getD a (grid0Int 89 a)=_
    rw [Brow089_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 89 a wRow089 wRow089_compute
  · change bRow090.getD a (grid0Int 90 a)=_
    rw [Brow090_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 90 a wRow090 wRow090_compute
  · change bRow091.getD a (grid0Int 91 a)=_
    rw [Brow091_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 91 a wRow091 wRow091_compute
  · change bRow092.getD a (grid0Int 92 a)=_
    rw [Brow092_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 92 a wRow092 wRow092_compute
  · change bRow093.getD a (grid0Int 93 a)=_
    rw [Brow093_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 93 a wRow093 wRow093_compute
  · change bRow094.getD a (grid0Int 94 a)=_
    rw [Brow094_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 94 a wRow094 wRow094_compute
  · change bRow095.getD a (grid0Int 95 a)=_
    rw [Brow095_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 95 a wRow095 wRow095_compute
  · change bRow096.getD a (grid0Int 96 a)=_
    rw [Brow096_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 96 a wRow096 wRow096_compute
#print axioms Adata_eq_block05
#print axioms Bbase_eq_block05
end ATK.D256Tail.Scaled.LiteralRows
