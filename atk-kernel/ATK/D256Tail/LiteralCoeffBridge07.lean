import ATK.D256Tail.LiteralWCheck07
import ATK.D256Tail.LiteralGridCheck07
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block07 (k : ℕ) (hl : 113≤k) (hu : k≤128) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow113_compute,grid1_from_row 113 wRow113 wRow113_compute]
  · rw [Arow114_compute,grid1_from_row 114 wRow114 wRow114_compute]
  · rw [Arow115_compute,grid1_from_row 115 wRow115 wRow115_compute]
  · rw [Arow116_compute,grid1_from_row 116 wRow116 wRow116_compute]
  · rw [Arow117_compute,grid1_from_row 117 wRow117 wRow117_compute]
  · rw [Arow118_compute,grid1_from_row 118 wRow118 wRow118_compute]
  · rw [Arow119_compute,grid1_from_row 119 wRow119 wRow119_compute]
  · rw [Arow120_compute,grid1_from_row 120 wRow120 wRow120_compute]
  · rw [Arow121_compute,grid1_from_row 121 wRow121 wRow121_compute]
  · rw [Arow122_compute,grid1_from_row 122 wRow122 wRow122_compute]
  · rw [Arow123_compute,grid1_from_row 123 wRow123 wRow123_compute]
  · rw [Arow124_compute,grid1_from_row 124 wRow124 wRow124_compute]
  · rw [Arow125_compute,grid1_from_row 125 wRow125 wRow125_compute]
  · rw [Arow126_compute,grid1_from_row 126 wRow126 wRow126_compute]
  · rw [Arow127_compute,grid1_from_row 127 wRow127 wRow127_compute]
  · rw [Arow128_compute,grid1_from_row 128 wRow128 wRow128_compute]
theorem Bbase_eq_block07 (k a : ℕ) (hl : 113≤k) (hu : k≤128) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow113.getD a (grid0Int 113 a)=_
    rw [Brow113_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 113 a wRow113 wRow113_compute
  · change bRow114.getD a (grid0Int 114 a)=_
    rw [Brow114_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 114 a wRow114 wRow114_compute
  · change bRow115.getD a (grid0Int 115 a)=_
    rw [Brow115_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 115 a wRow115 wRow115_compute
  · change bRow116.getD a (grid0Int 116 a)=_
    rw [Brow116_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 116 a wRow116 wRow116_compute
  · change bRow117.getD a (grid0Int 117 a)=_
    rw [Brow117_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 117 a wRow117 wRow117_compute
  · change bRow118.getD a (grid0Int 118 a)=_
    rw [Brow118_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 118 a wRow118 wRow118_compute
  · change bRow119.getD a (grid0Int 119 a)=_
    rw [Brow119_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 119 a wRow119 wRow119_compute
  · change bRow120.getD a (grid0Int 120 a)=_
    rw [Brow120_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 120 a wRow120 wRow120_compute
  · change bRow121.getD a (grid0Int 121 a)=_
    rw [Brow121_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 121 a wRow121 wRow121_compute
  · change bRow122.getD a (grid0Int 122 a)=_
    rw [Brow122_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 122 a wRow122 wRow122_compute
  · change bRow123.getD a (grid0Int 123 a)=_
    rw [Brow123_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 123 a wRow123 wRow123_compute
  · change bRow124.getD a (grid0Int 124 a)=_
    rw [Brow124_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 124 a wRow124 wRow124_compute
  · change bRow125.getD a (grid0Int 125 a)=_
    rw [Brow125_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 125 a wRow125 wRow125_compute
  · change bRow126.getD a (grid0Int 126 a)=_
    rw [Brow126_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 126 a wRow126 wRow126_compute
  · change bRow127.getD a (grid0Int 127 a)=_
    rw [Brow127_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 127 a wRow127 wRow127_compute
  · change bRow128.getD a (grid0Int 128 a)=_
    rw [Brow128_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 128 a wRow128 wRow128_compute
#print axioms Adata_eq_block07
#print axioms Bbase_eq_block07
end ATK.D256Tail.Scaled.LiteralRows
