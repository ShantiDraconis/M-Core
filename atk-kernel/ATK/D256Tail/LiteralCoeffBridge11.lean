import ATK.D256Tail.LiteralWCheck11
import ATK.D256Tail.LiteralGridCheck11
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block11 (k : ℕ) (hl : 177≤k) (hu : k≤192) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow177_compute,grid1_from_row 177 wRow177 wRow177_compute]
  · rw [Arow178_compute,grid1_from_row 178 wRow178 wRow178_compute]
  · rw [Arow179_compute,grid1_from_row 179 wRow179 wRow179_compute]
  · rw [Arow180_compute,grid1_from_row 180 wRow180 wRow180_compute]
  · rw [Arow181_compute,grid1_from_row 181 wRow181 wRow181_compute]
  · rw [Arow182_compute,grid1_from_row 182 wRow182 wRow182_compute]
  · rw [Arow183_compute,grid1_from_row 183 wRow183 wRow183_compute]
  · rw [Arow184_compute,grid1_from_row 184 wRow184 wRow184_compute]
  · rw [Arow185_compute,grid1_from_row 185 wRow185 wRow185_compute]
  · rw [Arow186_compute,grid1_from_row 186 wRow186 wRow186_compute]
  · rw [Arow187_compute,grid1_from_row 187 wRow187 wRow187_compute]
  · rw [Arow188_compute,grid1_from_row 188 wRow188 wRow188_compute]
  · rw [Arow189_compute,grid1_from_row 189 wRow189 wRow189_compute]
  · rw [Arow190_compute,grid1_from_row 190 wRow190 wRow190_compute]
  · rw [Arow191_compute,grid1_from_row 191 wRow191 wRow191_compute]
  · rw [Arow192_compute,grid1_from_row 192 wRow192 wRow192_compute]
theorem Bbase_eq_block11 (k a : ℕ) (hl : 177≤k) (hu : k≤192) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow177.getD a (grid0Int 177 a)=_
    rw [Brow177_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 177 a wRow177 wRow177_compute
  · change bRow178.getD a (grid0Int 178 a)=_
    rw [Brow178_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 178 a wRow178 wRow178_compute
  · change bRow179.getD a (grid0Int 179 a)=_
    rw [Brow179_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 179 a wRow179 wRow179_compute
  · change bRow180.getD a (grid0Int 180 a)=_
    rw [Brow180_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 180 a wRow180 wRow180_compute
  · change bRow181.getD a (grid0Int 181 a)=_
    rw [Brow181_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 181 a wRow181 wRow181_compute
  · change bRow182.getD a (grid0Int 182 a)=_
    rw [Brow182_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 182 a wRow182 wRow182_compute
  · change bRow183.getD a (grid0Int 183 a)=_
    rw [Brow183_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 183 a wRow183 wRow183_compute
  · change bRow184.getD a (grid0Int 184 a)=_
    rw [Brow184_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 184 a wRow184 wRow184_compute
  · change bRow185.getD a (grid0Int 185 a)=_
    rw [Brow185_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 185 a wRow185 wRow185_compute
  · change bRow186.getD a (grid0Int 186 a)=_
    rw [Brow186_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 186 a wRow186 wRow186_compute
  · change bRow187.getD a (grid0Int 187 a)=_
    rw [Brow187_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 187 a wRow187 wRow187_compute
  · change bRow188.getD a (grid0Int 188 a)=_
    rw [Brow188_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 188 a wRow188 wRow188_compute
  · change bRow189.getD a (grid0Int 189 a)=_
    rw [Brow189_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 189 a wRow189 wRow189_compute
  · change bRow190.getD a (grid0Int 190 a)=_
    rw [Brow190_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 190 a wRow190 wRow190_compute
  · change bRow191.getD a (grid0Int 191 a)=_
    rw [Brow191_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 191 a wRow191 wRow191_compute
  · change bRow192.getD a (grid0Int 192 a)=_
    rw [Brow192_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 192 a wRow192 wRow192_compute
#print axioms Adata_eq_block11
#print axioms Bbase_eq_block11
end ATK.D256Tail.Scaled.LiteralRows
