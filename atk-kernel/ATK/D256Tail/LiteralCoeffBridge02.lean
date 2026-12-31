import ATK.D256Tail.LiteralWCheck02
import ATK.D256Tail.LiteralGridCheck02
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block02 (k : ℕ) (hl : 33≤k) (hu : k≤48) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow033_compute,grid1_from_row 33 wRow033 wRow033_compute]
  · rw [Arow034_compute,grid1_from_row 34 wRow034 wRow034_compute]
  · rw [Arow035_compute,grid1_from_row 35 wRow035 wRow035_compute]
  · rw [Arow036_compute,grid1_from_row 36 wRow036 wRow036_compute]
  · rw [Arow037_compute,grid1_from_row 37 wRow037 wRow037_compute]
  · rw [Arow038_compute,grid1_from_row 38 wRow038 wRow038_compute]
  · rw [Arow039_compute,grid1_from_row 39 wRow039 wRow039_compute]
  · rw [Arow040_compute,grid1_from_row 40 wRow040 wRow040_compute]
  · rw [Arow041_compute,grid1_from_row 41 wRow041 wRow041_compute]
  · rw [Arow042_compute,grid1_from_row 42 wRow042 wRow042_compute]
  · rw [Arow043_compute,grid1_from_row 43 wRow043 wRow043_compute]
  · rw [Arow044_compute,grid1_from_row 44 wRow044 wRow044_compute]
  · rw [Arow045_compute,grid1_from_row 45 wRow045 wRow045_compute]
  · rw [Arow046_compute,grid1_from_row 46 wRow046 wRow046_compute]
  · rw [Arow047_compute,grid1_from_row 47 wRow047 wRow047_compute]
  · rw [Arow048_compute,grid1_from_row 48 wRow048 wRow048_compute]
theorem Bbase_eq_block02 (k a : ℕ) (hl : 33≤k) (hu : k≤48) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow033.getD a (grid0Int 33 a)=_
    rw [Brow033_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 33 a wRow033 wRow033_compute
  · change bRow034.getD a (grid0Int 34 a)=_
    rw [Brow034_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 34 a wRow034 wRow034_compute
  · change bRow035.getD a (grid0Int 35 a)=_
    rw [Brow035_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 35 a wRow035 wRow035_compute
  · change bRow036.getD a (grid0Int 36 a)=_
    rw [Brow036_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 36 a wRow036 wRow036_compute
  · change bRow037.getD a (grid0Int 37 a)=_
    rw [Brow037_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 37 a wRow037 wRow037_compute
  · change bRow038.getD a (grid0Int 38 a)=_
    rw [Brow038_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 38 a wRow038 wRow038_compute
  · change bRow039.getD a (grid0Int 39 a)=_
    rw [Brow039_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 39 a wRow039 wRow039_compute
  · change bRow040.getD a (grid0Int 40 a)=_
    rw [Brow040_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 40 a wRow040 wRow040_compute
  · change bRow041.getD a (grid0Int 41 a)=_
    rw [Brow041_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 41 a wRow041 wRow041_compute
  · change bRow042.getD a (grid0Int 42 a)=_
    rw [Brow042_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 42 a wRow042 wRow042_compute
  · change bRow043.getD a (grid0Int 43 a)=_
    rw [Brow043_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 43 a wRow043 wRow043_compute
  · change bRow044.getD a (grid0Int 44 a)=_
    rw [Brow044_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 44 a wRow044 wRow044_compute
  · change bRow045.getD a (grid0Int 45 a)=_
    rw [Brow045_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 45 a wRow045 wRow045_compute
  · change bRow046.getD a (grid0Int 46 a)=_
    rw [Brow046_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 46 a wRow046 wRow046_compute
  · change bRow047.getD a (grid0Int 47 a)=_
    rw [Brow047_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 47 a wRow047 wRow047_compute
  · change bRow048.getD a (grid0Int 48 a)=_
    rw [Brow048_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 48 a wRow048 wRow048_compute
#print axioms Adata_eq_block02
#print axioms Bbase_eq_block02
end ATK.D256Tail.Scaled.LiteralRows
