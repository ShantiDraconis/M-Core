import ATK.D256Tail.LiteralWCheck01
import ATK.D256Tail.LiteralGridCheck01
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block01 (k : ℕ) (hl : 17≤k) (hu : k≤32) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow017_compute,grid1_from_row 17 wRow017 wRow017_compute]
  · rw [Arow018_compute,grid1_from_row 18 wRow018 wRow018_compute]
  · rw [Arow019_compute,grid1_from_row 19 wRow019 wRow019_compute]
  · rw [Arow020_compute,grid1_from_row 20 wRow020 wRow020_compute]
  · rw [Arow021_compute,grid1_from_row 21 wRow021 wRow021_compute]
  · rw [Arow022_compute,grid1_from_row 22 wRow022 wRow022_compute]
  · rw [Arow023_compute,grid1_from_row 23 wRow023 wRow023_compute]
  · rw [Arow024_compute,grid1_from_row 24 wRow024 wRow024_compute]
  · rw [Arow025_compute,grid1_from_row 25 wRow025 wRow025_compute]
  · rw [Arow026_compute,grid1_from_row 26 wRow026 wRow026_compute]
  · rw [Arow027_compute,grid1_from_row 27 wRow027 wRow027_compute]
  · rw [Arow028_compute,grid1_from_row 28 wRow028 wRow028_compute]
  · rw [Arow029_compute,grid1_from_row 29 wRow029 wRow029_compute]
  · rw [Arow030_compute,grid1_from_row 30 wRow030 wRow030_compute]
  · rw [Arow031_compute,grid1_from_row 31 wRow031 wRow031_compute]
  · rw [Arow032_compute,grid1_from_row 32 wRow032 wRow032_compute]
theorem Bbase_eq_block01 (k a : ℕ) (hl : 17≤k) (hu : k≤32) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow017.getD a (grid0Int 17 a)=_
    rw [Brow017_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 17 a wRow017 wRow017_compute
  · change bRow018.getD a (grid0Int 18 a)=_
    rw [Brow018_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 18 a wRow018 wRow018_compute
  · change bRow019.getD a (grid0Int 19 a)=_
    rw [Brow019_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 19 a wRow019 wRow019_compute
  · change bRow020.getD a (grid0Int 20 a)=_
    rw [Brow020_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 20 a wRow020 wRow020_compute
  · change bRow021.getD a (grid0Int 21 a)=_
    rw [Brow021_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 21 a wRow021 wRow021_compute
  · change bRow022.getD a (grid0Int 22 a)=_
    rw [Brow022_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 22 a wRow022 wRow022_compute
  · change bRow023.getD a (grid0Int 23 a)=_
    rw [Brow023_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 23 a wRow023 wRow023_compute
  · change bRow024.getD a (grid0Int 24 a)=_
    rw [Brow024_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 24 a wRow024 wRow024_compute
  · change bRow025.getD a (grid0Int 25 a)=_
    rw [Brow025_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 25 a wRow025 wRow025_compute
  · change bRow026.getD a (grid0Int 26 a)=_
    rw [Brow026_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 26 a wRow026 wRow026_compute
  · change bRow027.getD a (grid0Int 27 a)=_
    rw [Brow027_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 27 a wRow027 wRow027_compute
  · change bRow028.getD a (grid0Int 28 a)=_
    rw [Brow028_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 28 a wRow028 wRow028_compute
  · change bRow029.getD a (grid0Int 29 a)=_
    rw [Brow029_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 29 a wRow029 wRow029_compute
  · change bRow030.getD a (grid0Int 30 a)=_
    rw [Brow030_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 30 a wRow030 wRow030_compute
  · change bRow031.getD a (grid0Int 31 a)=_
    rw [Brow031_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 31 a wRow031 wRow031_compute
  · change bRow032.getD a (grid0Int 32 a)=_
    rw [Brow032_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 32 a wRow032 wRow032_compute
#print axioms Adata_eq_block01
#print axioms Bbase_eq_block01
end ATK.D256Tail.Scaled.LiteralRows
