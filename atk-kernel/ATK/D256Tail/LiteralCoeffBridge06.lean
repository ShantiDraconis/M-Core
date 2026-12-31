import ATK.D256Tail.LiteralWCheck06
import ATK.D256Tail.LiteralGridCheck06
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block06 (k : ℕ) (hl : 97≤k) (hu : k≤112) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow097_compute,grid1_from_row 97 wRow097 wRow097_compute]
  · rw [Arow098_compute,grid1_from_row 98 wRow098 wRow098_compute]
  · rw [Arow099_compute,grid1_from_row 99 wRow099 wRow099_compute]
  · rw [Arow100_compute,grid1_from_row 100 wRow100 wRow100_compute]
  · rw [Arow101_compute,grid1_from_row 101 wRow101 wRow101_compute]
  · rw [Arow102_compute,grid1_from_row 102 wRow102 wRow102_compute]
  · rw [Arow103_compute,grid1_from_row 103 wRow103 wRow103_compute]
  · rw [Arow104_compute,grid1_from_row 104 wRow104 wRow104_compute]
  · rw [Arow105_compute,grid1_from_row 105 wRow105 wRow105_compute]
  · rw [Arow106_compute,grid1_from_row 106 wRow106 wRow106_compute]
  · rw [Arow107_compute,grid1_from_row 107 wRow107 wRow107_compute]
  · rw [Arow108_compute,grid1_from_row 108 wRow108 wRow108_compute]
  · rw [Arow109_compute,grid1_from_row 109 wRow109 wRow109_compute]
  · rw [Arow110_compute,grid1_from_row 110 wRow110 wRow110_compute]
  · rw [Arow111_compute,grid1_from_row 111 wRow111 wRow111_compute]
  · rw [Arow112_compute,grid1_from_row 112 wRow112 wRow112_compute]
theorem Bbase_eq_block06 (k a : ℕ) (hl : 97≤k) (hu : k≤112) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow097.getD a (grid0Int 97 a)=_
    rw [Brow097_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 97 a wRow097 wRow097_compute
  · change bRow098.getD a (grid0Int 98 a)=_
    rw [Brow098_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 98 a wRow098 wRow098_compute
  · change bRow099.getD a (grid0Int 99 a)=_
    rw [Brow099_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 99 a wRow099 wRow099_compute
  · change bRow100.getD a (grid0Int 100 a)=_
    rw [Brow100_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 100 a wRow100 wRow100_compute
  · change bRow101.getD a (grid0Int 101 a)=_
    rw [Brow101_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 101 a wRow101 wRow101_compute
  · change bRow102.getD a (grid0Int 102 a)=_
    rw [Brow102_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 102 a wRow102 wRow102_compute
  · change bRow103.getD a (grid0Int 103 a)=_
    rw [Brow103_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 103 a wRow103 wRow103_compute
  · change bRow104.getD a (grid0Int 104 a)=_
    rw [Brow104_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 104 a wRow104 wRow104_compute
  · change bRow105.getD a (grid0Int 105 a)=_
    rw [Brow105_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 105 a wRow105 wRow105_compute
  · change bRow106.getD a (grid0Int 106 a)=_
    rw [Brow106_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 106 a wRow106 wRow106_compute
  · change bRow107.getD a (grid0Int 107 a)=_
    rw [Brow107_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 107 a wRow107 wRow107_compute
  · change bRow108.getD a (grid0Int 108 a)=_
    rw [Brow108_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 108 a wRow108 wRow108_compute
  · change bRow109.getD a (grid0Int 109 a)=_
    rw [Brow109_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 109 a wRow109 wRow109_compute
  · change bRow110.getD a (grid0Int 110 a)=_
    rw [Brow110_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 110 a wRow110 wRow110_compute
  · change bRow111.getD a (grid0Int 111 a)=_
    rw [Brow111_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 111 a wRow111 wRow111_compute
  · change bRow112.getD a (grid0Int 112 a)=_
    rw [Brow112_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 112 a wRow112 wRow112_compute
#print axioms Adata_eq_block06
#print axioms Bbase_eq_block06
end ATK.D256Tail.Scaled.LiteralRows
