import ATK.D256Tail.LiteralWCheck04
import ATK.D256Tail.LiteralGridCheck04
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block04 (k : ℕ) (hl : 65≤k) (hu : k≤80) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow065_compute,grid1_from_row 65 wRow065 wRow065_compute]
  · rw [Arow066_compute,grid1_from_row 66 wRow066 wRow066_compute]
  · rw [Arow067_compute,grid1_from_row 67 wRow067 wRow067_compute]
  · rw [Arow068_compute,grid1_from_row 68 wRow068 wRow068_compute]
  · rw [Arow069_compute,grid1_from_row 69 wRow069 wRow069_compute]
  · rw [Arow070_compute,grid1_from_row 70 wRow070 wRow070_compute]
  · rw [Arow071_compute,grid1_from_row 71 wRow071 wRow071_compute]
  · rw [Arow072_compute,grid1_from_row 72 wRow072 wRow072_compute]
  · rw [Arow073_compute,grid1_from_row 73 wRow073 wRow073_compute]
  · rw [Arow074_compute,grid1_from_row 74 wRow074 wRow074_compute]
  · rw [Arow075_compute,grid1_from_row 75 wRow075 wRow075_compute]
  · rw [Arow076_compute,grid1_from_row 76 wRow076 wRow076_compute]
  · rw [Arow077_compute,grid1_from_row 77 wRow077 wRow077_compute]
  · rw [Arow078_compute,grid1_from_row 78 wRow078 wRow078_compute]
  · rw [Arow079_compute,grid1_from_row 79 wRow079 wRow079_compute]
  · rw [Arow080_compute,grid1_from_row 80 wRow080 wRow080_compute]
theorem Bbase_eq_block04 (k a : ℕ) (hl : 65≤k) (hu : k≤80) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow065.getD a (grid0Int 65 a)=_
    rw [Brow065_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 65 a wRow065 wRow065_compute
  · change bRow066.getD a (grid0Int 66 a)=_
    rw [Brow066_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 66 a wRow066 wRow066_compute
  · change bRow067.getD a (grid0Int 67 a)=_
    rw [Brow067_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 67 a wRow067 wRow067_compute
  · change bRow068.getD a (grid0Int 68 a)=_
    rw [Brow068_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 68 a wRow068 wRow068_compute
  · change bRow069.getD a (grid0Int 69 a)=_
    rw [Brow069_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 69 a wRow069 wRow069_compute
  · change bRow070.getD a (grid0Int 70 a)=_
    rw [Brow070_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 70 a wRow070 wRow070_compute
  · change bRow071.getD a (grid0Int 71 a)=_
    rw [Brow071_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 71 a wRow071 wRow071_compute
  · change bRow072.getD a (grid0Int 72 a)=_
    rw [Brow072_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 72 a wRow072 wRow072_compute
  · change bRow073.getD a (grid0Int 73 a)=_
    rw [Brow073_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 73 a wRow073 wRow073_compute
  · change bRow074.getD a (grid0Int 74 a)=_
    rw [Brow074_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 74 a wRow074 wRow074_compute
  · change bRow075.getD a (grid0Int 75 a)=_
    rw [Brow075_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 75 a wRow075 wRow075_compute
  · change bRow076.getD a (grid0Int 76 a)=_
    rw [Brow076_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 76 a wRow076 wRow076_compute
  · change bRow077.getD a (grid0Int 77 a)=_
    rw [Brow077_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 77 a wRow077 wRow077_compute
  · change bRow078.getD a (grid0Int 78 a)=_
    rw [Brow078_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 78 a wRow078 wRow078_compute
  · change bRow079.getD a (grid0Int 79 a)=_
    rw [Brow079_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 79 a wRow079 wRow079_compute
  · change bRow080.getD a (grid0Int 80 a)=_
    rw [Brow080_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 80 a wRow080 wRow080_compute
#print axioms Adata_eq_block04
#print axioms Bbase_eq_block04
end ATK.D256Tail.Scaled.LiteralRows
