import ATK.D256Tail.LiteralWCheck00
import ATK.D256Tail.LiteralGridCheck00
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block00 (k : ℕ) (hl : 1≤k) (hu : k≤16) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow001_compute,grid1_from_row 1 wRow001 wRow001_compute]
  · rw [Arow002_compute,grid1_from_row 2 wRow002 wRow002_compute]
  · rw [Arow003_compute,grid1_from_row 3 wRow003 wRow003_compute]
  · rw [Arow004_compute,grid1_from_row 4 wRow004 wRow004_compute]
  · rw [Arow005_compute,grid1_from_row 5 wRow005 wRow005_compute]
  · rw [Arow006_compute,grid1_from_row 6 wRow006 wRow006_compute]
  · rw [Arow007_compute,grid1_from_row 7 wRow007 wRow007_compute]
  · rw [Arow008_compute,grid1_from_row 8 wRow008 wRow008_compute]
  · rw [Arow009_compute,grid1_from_row 9 wRow009 wRow009_compute]
  · rw [Arow010_compute,grid1_from_row 10 wRow010 wRow010_compute]
  · rw [Arow011_compute,grid1_from_row 11 wRow011 wRow011_compute]
  · rw [Arow012_compute,grid1_from_row 12 wRow012 wRow012_compute]
  · rw [Arow013_compute,grid1_from_row 13 wRow013 wRow013_compute]
  · rw [Arow014_compute,grid1_from_row 14 wRow014 wRow014_compute]
  · rw [Arow015_compute,grid1_from_row 15 wRow015 wRow015_compute]
  · rw [Arow016_compute,grid1_from_row 16 wRow016 wRow016_compute]
theorem Bbase_eq_block00 (k a : ℕ) (hl : 1≤k) (hu : k≤16) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow001.getD a (grid0Int 1 a)=_
    rw [Brow001_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 1 a wRow001 wRow001_compute
  · change bRow002.getD a (grid0Int 2 a)=_
    rw [Brow002_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 2 a wRow002 wRow002_compute
  · change bRow003.getD a (grid0Int 3 a)=_
    rw [Brow003_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 3 a wRow003 wRow003_compute
  · change bRow004.getD a (grid0Int 4 a)=_
    rw [Brow004_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 4 a wRow004 wRow004_compute
  · change bRow005.getD a (grid0Int 5 a)=_
    rw [Brow005_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 5 a wRow005 wRow005_compute
  · change bRow006.getD a (grid0Int 6 a)=_
    rw [Brow006_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 6 a wRow006 wRow006_compute
  · change bRow007.getD a (grid0Int 7 a)=_
    rw [Brow007_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 7 a wRow007 wRow007_compute
  · change bRow008.getD a (grid0Int 8 a)=_
    rw [Brow008_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 8 a wRow008 wRow008_compute
  · change bRow009.getD a (grid0Int 9 a)=_
    rw [Brow009_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 9 a wRow009 wRow009_compute
  · change bRow010.getD a (grid0Int 10 a)=_
    rw [Brow010_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 10 a wRow010 wRow010_compute
  · change bRow011.getD a (grid0Int 11 a)=_
    rw [Brow011_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 11 a wRow011 wRow011_compute
  · change bRow012.getD a (grid0Int 12 a)=_
    rw [Brow012_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 12 a wRow012 wRow012_compute
  · change bRow013.getD a (grid0Int 13 a)=_
    rw [Brow013_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 13 a wRow013 wRow013_compute
  · change bRow014.getD a (grid0Int 14 a)=_
    rw [Brow014_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 14 a wRow014 wRow014_compute
  · change bRow015.getD a (grid0Int 15 a)=_
    rw [Brow015_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 15 a wRow015 wRow015_compute
  · change bRow016.getD a (grid0Int 16 a)=_
    rw [Brow016_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 16 a wRow016 wRow016_compute
#print axioms Adata_eq_block00
#print axioms Bbase_eq_block00
end ATK.D256Tail.Scaled.LiteralRows
