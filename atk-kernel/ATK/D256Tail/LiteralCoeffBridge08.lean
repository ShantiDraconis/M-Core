import ATK.D256Tail.LiteralWCheck08
import ATK.D256Tail.LiteralGridCheck08
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Adata_eq_block08 (k : ℕ) (hl : 129≤k) (hu : k≤144) : Adata k=grid1Int k := by
  interval_cases k
  · rw [Arow129_compute,grid1_from_row 129 wRow129 wRow129_compute]
  · rw [Arow130_compute,grid1_from_row 130 wRow130 wRow130_compute]
  · rw [Arow131_compute,grid1_from_row 131 wRow131 wRow131_compute]
  · rw [Arow132_compute,grid1_from_row 132 wRow132 wRow132_compute]
  · rw [Arow133_compute,grid1_from_row 133 wRow133 wRow133_compute]
  · rw [Arow134_compute,grid1_from_row 134 wRow134 wRow134_compute]
  · rw [Arow135_compute,grid1_from_row 135 wRow135 wRow135_compute]
  · rw [Arow136_compute,grid1_from_row 136 wRow136 wRow136_compute]
  · rw [Arow137_compute,grid1_from_row 137 wRow137 wRow137_compute]
  · rw [Arow138_compute,grid1_from_row 138 wRow138 wRow138_compute]
  · rw [Arow139_compute,grid1_from_row 139 wRow139 wRow139_compute]
  · rw [Arow140_compute,grid1_from_row 140 wRow140 wRow140_compute]
  · rw [Arow141_compute,grid1_from_row 141 wRow141 wRow141_compute]
  · rw [Arow142_compute,grid1_from_row 142 wRow142 wRow142_compute]
  · rw [Arow143_compute,grid1_from_row 143 wRow143 wRow143_compute]
  · rw [Arow144_compute,grid1_from_row 144 wRow144 wRow144_compute]
theorem Bbase_eq_block08 (k a : ℕ) (hl : 129≤k) (hu : k≤144) (ha : a<k) : Bbase k a=grid0Int k a := by
  interval_cases k
  · change bRow129.getD a (grid0Int 129 a)=_
    rw [Brow129_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 129 a wRow129 wRow129_compute
  · change bRow130.getD a (grid0Int 130 a)=_
    rw [Brow130_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 130 a wRow130 wRow130_compute
  · change bRow131.getD a (grid0Int 131 a)=_
    rw [Brow131_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 131 a wRow131 wRow131_compute
  · change bRow132.getD a (grid0Int 132 a)=_
    rw [Brow132_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 132 a wRow132 wRow132_compute
  · change bRow133.getD a (grid0Int 133 a)=_
    rw [Brow133_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 133 a wRow133 wRow133_compute
  · change bRow134.getD a (grid0Int 134 a)=_
    rw [Brow134_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 134 a wRow134 wRow134_compute
  · change bRow135.getD a (grid0Int 135 a)=_
    rw [Brow135_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 135 a wRow135 wRow135_compute
  · change bRow136.getD a (grid0Int 136 a)=_
    rw [Brow136_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 136 a wRow136 wRow136_compute
  · change bRow137.getD a (grid0Int 137 a)=_
    rw [Brow137_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 137 a wRow137 wRow137_compute
  · change bRow138.getD a (grid0Int 138 a)=_
    rw [Brow138_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 138 a wRow138 wRow138_compute
  · change bRow139.getD a (grid0Int 139 a)=_
    rw [Brow139_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 139 a wRow139 wRow139_compute
  · change bRow140.getD a (grid0Int 140 a)=_
    rw [Brow140_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 140 a wRow140 wRow140_compute
  · change bRow141.getD a (grid0Int 141 a)=_
    rw [Brow141_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 141 a wRow141 wRow141_compute
  · change bRow142.getD a (grid0Int 142 a)=_
    rw [Brow142_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 142 a wRow142 wRow142_compute
  · change bRow143.getD a (grid0Int 143 a)=_
    rw [Brow143_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 143 a wRow143 wRow143_compute
  · change bRow144.getD a (grid0Int 144 a)=_
    rw [Brow144_compute,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using ha),List.getElem_ofFn]
    exact grid0_from_row 144 a wRow144 wRow144_compute
#print axioms Adata_eq_block08
#print axioms Bbase_eq_block08
end ATK.D256Tail.Scaled.LiteralRows
