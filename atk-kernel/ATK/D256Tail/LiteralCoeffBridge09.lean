import ATK.D256Tail.LiteralWCheck09
import ATK.D256Tail.LiteralGridCheck09
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block09 (k : ℕ) (hl : 145≤k) (hu : k≤160) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow145_compute,grid1_from_row 145 wRow145 wRow145_compute]
  · rw [Arow146_compute,grid1_from_row 146 wRow146 wRow146_compute]
  · rw [Arow147_compute,grid1_from_row 147 wRow147 wRow147_compute]
  · rw [Arow148_compute,grid1_from_row 148 wRow148 wRow148_compute]
  · rw [Arow149_compute,grid1_from_row 149 wRow149 wRow149_compute]
  · rw [Arow150_compute,grid1_from_row 150 wRow150 wRow150_compute]
  · rw [Arow151_compute,grid1_from_row 151 wRow151 wRow151_compute]
  · rw [Arow152_compute,grid1_from_row 152 wRow152 wRow152_compute]
  · rw [Arow153_compute,grid1_from_row 153 wRow153 wRow153_compute]
  · rw [Arow154_compute,grid1_from_row 154 wRow154 wRow154_compute]
  · rw [Arow155_compute,grid1_from_row 155 wRow155 wRow155_compute]
  · rw [Arow156_compute,grid1_from_row 156 wRow156 wRow156_compute]
  · rw [Arow157_compute,grid1_from_row 157 wRow157 wRow157_compute]
  · rw [Arow158_compute,grid1_from_row 158 wRow158 wRow158_compute]
  · rw [Arow159_compute,grid1_from_row 159 wRow159 wRow159_compute]
  · rw [Arow160_compute,grid1_from_row 160 wRow160 wRow160_compute]
theorem Bbase_eq_block09 (k a : ℕ) (hl : 145≤k) (hu : k≤160) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow145.getD a (grid0Int 145 a)=_
    rw [Brow145_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 145 a wRow145 wRow145_compute
  · change bRow146.getD a (grid0Int 146 a)=_
    rw [Brow146_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 146 a wRow146 wRow146_compute
  · change bRow147.getD a (grid0Int 147 a)=_
    rw [Brow147_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 147 a wRow147 wRow147_compute
  · change bRow148.getD a (grid0Int 148 a)=_
    rw [Brow148_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 148 a wRow148 wRow148_compute
  · change bRow149.getD a (grid0Int 149 a)=_
    rw [Brow149_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 149 a wRow149 wRow149_compute
  · change bRow150.getD a (grid0Int 150 a)=_
    rw [Brow150_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 150 a wRow150 wRow150_compute
  · change bRow151.getD a (grid0Int 151 a)=_
    rw [Brow151_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 151 a wRow151 wRow151_compute
  · change bRow152.getD a (grid0Int 152 a)=_
    rw [Brow152_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 152 a wRow152 wRow152_compute
  · change bRow153.getD a (grid0Int 153 a)=_
    rw [Brow153_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 153 a wRow153 wRow153_compute
  · change bRow154.getD a (grid0Int 154 a)=_
    rw [Brow154_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 154 a wRow154 wRow154_compute
  · change bRow155.getD a (grid0Int 155 a)=_
    rw [Brow155_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 155 a wRow155 wRow155_compute
  · change bRow156.getD a (grid0Int 156 a)=_
    rw [Brow156_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 156 a wRow156 wRow156_compute
  · change bRow157.getD a (grid0Int 157 a)=_
    rw [Brow157_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 157 a wRow157 wRow157_compute
  · change bRow158.getD a (grid0Int 158 a)=_
    rw [Brow158_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 158 a wRow158 wRow158_compute
  · change bRow159.getD a (grid0Int 159 a)=_
    rw [Brow159_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 159 a wRow159 wRow159_compute
  · change bRow160.getD a (grid0Int 160 a)=_
    rw [Brow160_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 160 a wRow160 wRow160_compute
#print axioms Adata_eq_block09
#print axioms Bbase_eq_block09
end ATK.D256Tail.Scaled.LiteralRows
