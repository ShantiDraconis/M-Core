import ATK.D256Tail.LiteralWCheck03
import ATK.D256Tail.LiteralGridCheck03
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block03 (k : ℕ) (hl : 49≤k) (hu : k≤64) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow049_compute,grid1_from_row 49 wRow049 wRow049_compute]
  · rw [Arow050_compute,grid1_from_row 50 wRow050 wRow050_compute]
  · rw [Arow051_compute,grid1_from_row 51 wRow051 wRow051_compute]
  · rw [Arow052_compute,grid1_from_row 52 wRow052 wRow052_compute]
  · rw [Arow053_compute,grid1_from_row 53 wRow053 wRow053_compute]
  · rw [Arow054_compute,grid1_from_row 54 wRow054 wRow054_compute]
  · rw [Arow055_compute,grid1_from_row 55 wRow055 wRow055_compute]
  · rw [Arow056_compute,grid1_from_row 56 wRow056 wRow056_compute]
  · rw [Arow057_compute,grid1_from_row 57 wRow057 wRow057_compute]
  · rw [Arow058_compute,grid1_from_row 58 wRow058 wRow058_compute]
  · rw [Arow059_compute,grid1_from_row 59 wRow059 wRow059_compute]
  · rw [Arow060_compute,grid1_from_row 60 wRow060 wRow060_compute]
  · rw [Arow061_compute,grid1_from_row 61 wRow061 wRow061_compute]
  · rw [Arow062_compute,grid1_from_row 62 wRow062 wRow062_compute]
  · rw [Arow063_compute,grid1_from_row 63 wRow063 wRow063_compute]
  · rw [Arow064_compute,grid1_from_row 64 wRow064 wRow064_compute]
theorem Bbase_eq_block03 (k a : ℕ) (hl : 49≤k) (hu : k≤64) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow049.getD a (grid0Int 49 a)=_
    rw [Brow049_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 49 a wRow049 wRow049_compute
  · change bRow050.getD a (grid0Int 50 a)=_
    rw [Brow050_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 50 a wRow050 wRow050_compute
  · change bRow051.getD a (grid0Int 51 a)=_
    rw [Brow051_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 51 a wRow051 wRow051_compute
  · change bRow052.getD a (grid0Int 52 a)=_
    rw [Brow052_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 52 a wRow052 wRow052_compute
  · change bRow053.getD a (grid0Int 53 a)=_
    rw [Brow053_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 53 a wRow053 wRow053_compute
  · change bRow054.getD a (grid0Int 54 a)=_
    rw [Brow054_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 54 a wRow054 wRow054_compute
  · change bRow055.getD a (grid0Int 55 a)=_
    rw [Brow055_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 55 a wRow055 wRow055_compute
  · change bRow056.getD a (grid0Int 56 a)=_
    rw [Brow056_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 56 a wRow056 wRow056_compute
  · change bRow057.getD a (grid0Int 57 a)=_
    rw [Brow057_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 57 a wRow057 wRow057_compute
  · change bRow058.getD a (grid0Int 58 a)=_
    rw [Brow058_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 58 a wRow058 wRow058_compute
  · change bRow059.getD a (grid0Int 59 a)=_
    rw [Brow059_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 59 a wRow059 wRow059_compute
  · change bRow060.getD a (grid0Int 60 a)=_
    rw [Brow060_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 60 a wRow060 wRow060_compute
  · change bRow061.getD a (grid0Int 61 a)=_
    rw [Brow061_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 61 a wRow061 wRow061_compute
  · change bRow062.getD a (grid0Int 62 a)=_
    rw [Brow062_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 62 a wRow062 wRow062_compute
  · change bRow063.getD a (grid0Int 63 a)=_
    rw [Brow063_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 63 a wRow063 wRow063_compute
  · change bRow064.getD a (grid0Int 64 a)=_
    rw [Brow064_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 64 a wRow064 wRow064_compute
#print axioms Adata_eq_block03
#print axioms Bbase_eq_block03
end ATK.D256Tail.Scaled.LiteralRows
