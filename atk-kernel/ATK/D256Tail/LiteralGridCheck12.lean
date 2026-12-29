import ATK.D256Tail.GridHalfCompute
import ATK.D256Tail.LiteralAEquality
import ATK.D256Tail.LiteralWCheck12
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Arow193_compute : Adata 193 = grid1FromRow wRow193 := Arow193_standalone
theorem Trow193_literal : totalFromRow wRow193 = 3290262281937984213861988259807386238037648494520140066698308830961764661590369061550490923838120871275611180116 := by decide +kernel
theorem Brow193_half : bRow193.take (193/2+1) = List.ofFn (fun i : Fin (193/2+1) => grid0FromRow wRow193 193 i.val) := by decide +kernel
theorem Brow193_reflect : ∀ a : Fin 193, 193/2<a.val → bRow193.getD a.val 0 + bRow193.getD (193-a.val) 0 = Adata 193 - (3290262281937984213861988259807386238037648494520140066698308830961764661590369061550490923838120871275611180116) := by decide +kernel
theorem Brow193_compute : bRow193 = List.ofFn (fun i : Fin 193 => grid0FromRow wRow193 193 i.val) := by
  apply browFromHalf 193 (by decide) bRow193 wRow193 wRow193_compute (by decide) Brow193_half
  rw [←Arow193_compute,Trow193_literal]
  exact Brow193_reflect
theorem Arow194_compute : Adata 194 = grid1FromRow wRow194 := Arow194_standalone
theorem Trow194_literal : totalFromRow wRow194 = 515801014952944365190592707041203700424676810783818039348235391535963786600367753621408529260751404123326002728960 := by decide +kernel
theorem Brow194_half : bRow194.take (194/2+1) = List.ofFn (fun i : Fin (194/2+1) => grid0FromRow wRow194 194 i.val) := by decide +kernel
theorem Brow194_reflect : ∀ a : Fin 194, 194/2<a.val → bRow194.getD a.val 0 + bRow194.getD (194-a.val) 0 = Adata 194 - (515801014952944365190592707041203700424676810783818039348235391535963786600367753621408529260751404123326002728960) := by decide +kernel
theorem Brow194_compute : bRow194 = List.ofFn (fun i : Fin 194 => grid0FromRow wRow194 194 i.val) := by
  apply browFromHalf 194 (by decide) bRow194 wRow194 wRow194_compute (by decide) Brow194_half
  rw [←Arow194_compute,Trow194_literal]
  exact Brow194_reflect
theorem Arow195_compute : Adata 195 = grid1FromRow wRow195 := Arow195_standalone
theorem Trow195_literal : totalFromRow wRow195 = -371807538705919576411005043161604082021598057207831022411447530225965447550900160580676553543081351031707840963200 := by decide +kernel
theorem Brow195_half : bRow195.take (195/2+1) = List.ofFn (fun i : Fin (195/2+1) => grid0FromRow wRow195 195 i.val) := by decide +kernel
theorem Brow195_reflect : ∀ a : Fin 195, 195/2<a.val → bRow195.getD a.val 0 + bRow195.getD (195-a.val) 0 = Adata 195 - (-371807538705919576411005043161604082021598057207831022411447530225965447550900160580676553543081351031707840963200) := by decide +kernel
theorem Brow195_compute : bRow195 = List.ofFn (fun i : Fin 195 => grid0FromRow wRow195 195 i.val) := by
  apply browFromHalf 195 (by decide) bRow195 wRow195 wRow195_compute (by decide) Brow195_half
  rw [←Arow195_compute,Trow195_literal]
  exact Brow195_reflect
theorem Arow196_compute : Adata 196 = grid1FromRow wRow196 := Arow196_standalone
theorem Trow196_literal : totalFromRow wRow196 = 218839568156635212948688340438325459684893952307945517799520630239888997433928861831198928338992586784358022731648 := by decide +kernel
theorem Brow196_half : bRow196.take (196/2+1) = List.ofFn (fun i : Fin (196/2+1) => grid0FromRow wRow196 196 i.val) := by decide +kernel
theorem Brow196_reflect : ∀ a : Fin 196, 196/2<a.val → bRow196.getD a.val 0 + bRow196.getD (196-a.val) 0 = Adata 196 - (218839568156635212948688340438325459684893952307945517799520630239888997433928861831198928338992586784358022731648) := by decide +kernel
theorem Brow196_compute : bRow196 = List.ofFn (fun i : Fin 196 => grid0FromRow wRow196 196 i.val) := by
  apply browFromHalf 196 (by decide) bRow196 wRow196 wRow196_compute (by decide) Brow196_half
  rw [←Arow196_compute,Trow196_literal]
  exact Brow196_reflect
theorem Arow197_compute : Adata 197 = grid1FromRow wRow197 := Arow197_standalone
theorem Trow197_literal : totalFromRow wRow197 = 2432392281365096892076277352727548555250181009145347158181426371818378152435770472951990354573404942172485053992 := by decide +kernel
theorem Brow197_half : bRow197.take (197/2+1) = List.ofFn (fun i : Fin (197/2+1) => grid0FromRow wRow197 197 i.val) := by decide +kernel
theorem Brow197_reflect : ∀ a : Fin 197, 197/2<a.val → bRow197.getD a.val 0 + bRow197.getD (197-a.val) 0 = Adata 197 - (2432392281365096892076277352727548555250181009145347158181426371818378152435770472951990354573404942172485053992) := by decide +kernel
theorem Brow197_compute : bRow197 = List.ofFn (fun i : Fin 197 => grid0FromRow wRow197 197 i.val) := by
  apply browFromHalf 197 (by decide) bRow197 wRow197 wRow197_compute (by decide) Brow197_half
  rw [←Arow197_compute,Trow197_literal]
  exact Brow197_reflect
theorem Arow198_compute : Adata 198 = grid1FromRow wRow198 := Arow198_standalone
theorem Trow198_literal : totalFromRow wRow198 = -330318377513440396447983533954760485744119025520963433269852421871449942591624046670786600135713590726580090171136 := by decide +kernel
theorem Brow198_half : bRow198.take (198/2+1) = List.ofFn (fun i : Fin (198/2+1) => grid0FromRow wRow198 198 i.val) := by decide +kernel
theorem Brow198_reflect : ∀ a : Fin 198, 198/2<a.val → bRow198.getD a.val 0 + bRow198.getD (198-a.val) 0 = Adata 198 - (-330318377513440396447983533954760485744119025520963433269852421871449942591624046670786600135713590726580090171136) := by decide +kernel
theorem Brow198_compute : bRow198 = List.ofFn (fun i : Fin 198 => grid0FromRow wRow198 198 i.val) := by
  apply browFromHalf 198 (by decide) bRow198 wRow198 wRow198_compute (by decide) Brow198_half
  rw [←Arow198_compute,Trow198_literal]
  exact Brow198_reflect
theorem Arow199_compute : Adata 199 = grid1FromRow wRow199 := Arow199_standalone
theorem Trow199_literal : totalFromRow wRow199 = 3290559275724723775004997447326695437726519467074788495708957514781484201301556923576463969453358997058422784300 := by decide +kernel
theorem Brow199_half : bRow199.take (199/2+1) = List.ofFn (fun i : Fin (199/2+1) => grid0FromRow wRow199 199 i.val) := by decide +kernel
theorem Brow199_reflect : ∀ a : Fin 199, 199/2<a.val → bRow199.getD a.val 0 + bRow199.getD (199-a.val) 0 = Adata 199 - (3290559275724723775004997447326695437726519467074788495708957514781484201301556923576463969453358997058422784300) := by decide +kernel
theorem Brow199_compute : bRow199 = List.ofFn (fun i : Fin 199 => grid0FromRow wRow199 199 i.val) := by
  apply browFromHalf 199 (by decide) bRow199 wRow199 wRow199_compute (by decide) Brow199_half
  rw [←Arow199_compute,Trow199_literal]
  exact Brow199_reflect
theorem Arow200_compute : Adata 200 = grid1FromRow wRow200 := Arow200_standalone
theorem Trow200_literal : totalFromRow wRow200 = -392999400827539319820136841350290037092923336264182367712833895924808745745039856526918775786223659801854464124800 := by decide +kernel
theorem Brow200_half : bRow200.take (200/2+1) = List.ofFn (fun i : Fin (200/2+1) => grid0FromRow wRow200 200 i.val) := by decide +kernel
theorem Brow200_reflect : ∀ a : Fin 200, 200/2<a.val → bRow200.getD a.val 0 + bRow200.getD (200-a.val) 0 = Adata 200 - (-392999400827539319820136841350290037092923336264182367712833895924808745745039856526918775786223659801854464124800) := by decide +kernel
theorem Brow200_compute : bRow200 = List.ofFn (fun i : Fin 200 => grid0FromRow wRow200 200 i.val) := by
  apply browFromHalf 200 (by decide) bRow200 wRow200 wRow200_compute (by decide) Brow200_half
  rw [←Arow200_compute,Trow200_literal]
  exact Brow200_reflect
theorem Arow201_compute : Adata 201 = grid1FromRow wRow201 := Arow201_standalone
theorem Trow201_literal : totalFromRow wRow201 = 210903518415138596140122643000005187065060008588626110387692938862570453548610885330999037328218293275712084643840 := by decide +kernel
theorem Brow201_half : bRow201.take (201/2+1) = List.ofFn (fun i : Fin (201/2+1) => grid0FromRow wRow201 201 i.val) := by decide +kernel
theorem Brow201_reflect : ∀ a : Fin 201, 201/2<a.val → bRow201.getD a.val 0 + bRow201.getD (201-a.val) 0 = Adata 201 - (210903518415138596140122643000005187065060008588626110387692938862570453548610885330999037328218293275712084643840) := by decide +kernel
theorem Brow201_compute : bRow201 = List.ofFn (fun i : Fin 201 => grid0FromRow wRow201 201 i.val) := by
  apply browFromHalf 201 (by decide) bRow201 wRow201 wRow201_compute (by decide) Brow201_half
  rw [←Arow201_compute,Trow201_literal]
  exact Brow201_reflect
theorem Arow202_compute : Adata 202 = grid1FromRow wRow202 := Arow202_standalone
theorem Trow202_literal : totalFromRow wRow202 = 397720664743345154000500388868230418192457984368378313421344635604946138750320896887056795240365777514213546986496 := by decide +kernel
theorem Brow202_half : bRow202.take (202/2+1) = List.ofFn (fun i : Fin (202/2+1) => grid0FromRow wRow202 202 i.val) := by decide +kernel
theorem Brow202_reflect : ∀ a : Fin 202, 202/2<a.val → bRow202.getD a.val 0 + bRow202.getD (202-a.val) 0 = Adata 202 - (397720664743345154000500388868230418192457984368378313421344635604946138750320896887056795240365777514213546986496) := by decide +kernel
theorem Brow202_compute : bRow202 = List.ofFn (fun i : Fin 202 => grid0FromRow wRow202 202 i.val) := by
  apply browFromHalf 202 (by decide) bRow202 wRow202 wRow202_compute (by decide) Brow202_half
  rw [←Arow202_compute,Trow202_literal]
  exact Brow202_reflect
theorem Arow203_compute : Adata 203 = grid1FromRow wRow203 := Arow203_standalone
theorem Trow203_literal : totalFromRow wRow203 = 61525641210251426795698478538568749464287204552387580431986609704116892895718251368919503410857774162350178812484 := by decide +kernel
theorem Brow203_half : bRow203.take (203/2+1) = List.ofFn (fun i : Fin (203/2+1) => grid0FromRow wRow203 203 i.val) := by decide +kernel
theorem Brow203_reflect : ∀ a : Fin 203, 203/2<a.val → bRow203.getD a.val 0 + bRow203.getD (203-a.val) 0 = Adata 203 - (61525641210251426795698478538568749464287204552387580431986609704116892895718251368919503410857774162350178812484) := by decide +kernel
theorem Brow203_compute : bRow203 = List.ofFn (fun i : Fin 203 => grid0FromRow wRow203 203 i.val) := by
  apply browFromHalf 203 (by decide) bRow203 wRow203 wRow203_compute (by decide) Brow203_half
  rw [←Arow203_compute,Trow203_literal]
  exact Brow203_reflect
theorem Arow204_compute : Adata 204 = grid1FromRow wRow204 := Arow204_standalone
theorem Trow204_literal : totalFromRow wRow204 = -224509652113104564110592669493311870701291417854787320439347651969637501088359368653244112551891547804621517751296 := by decide +kernel
theorem Brow204_half : bRow204.take (204/2+1) = List.ofFn (fun i : Fin (204/2+1) => grid0FromRow wRow204 204 i.val) := by decide +kernel
theorem Brow204_reflect : ∀ a : Fin 204, 204/2<a.val → bRow204.getD a.val 0 + bRow204.getD (204-a.val) 0 = Adata 204 - (-224509652113104564110592669493311870701291417854787320439347651969637501088359368653244112551891547804621517751296) := by decide +kernel
theorem Brow204_compute : bRow204 = List.ofFn (fun i : Fin 204 => grid0FromRow wRow204 204 i.val) := by
  apply browFromHalf 204 (by decide) bRow204 wRow204 wRow204_compute (by decide) Brow204_half
  rw [←Arow204_compute,Trow204_literal]
  exact Brow204_reflect
theorem Arow205_compute : Adata 205 = grid1FromRow wRow205 := Arow205_standalone
theorem Trow205_literal : totalFromRow wRow205 = 76279827754221960995020938600394316666326465933543510458621393910475994722326324554406917681519364339636963046700 := by decide +kernel
theorem Brow205_half : bRow205.take (205/2+1) = List.ofFn (fun i : Fin (205/2+1) => grid0FromRow wRow205 205 i.val) := by decide +kernel
theorem Brow205_reflect : ∀ a : Fin 205, 205/2<a.val → bRow205.getD a.val 0 + bRow205.getD (205-a.val) 0 = Adata 205 - (76279827754221960995020938600394316666326465933543510458621393910475994722326324554406917681519364339636963046700) := by decide +kernel
theorem Brow205_compute : bRow205 = List.ofFn (fun i : Fin 205 => grid0FromRow wRow205 205 i.val) := by
  apply browFromHalf 205 (by decide) bRow205 wRow205 wRow205_compute (by decide) Brow205_half
  rw [←Arow205_compute,Trow205_literal]
  exact Brow205_reflect
theorem Arow206_compute : Adata 206 = grid1FromRow wRow206 := Arow206_standalone
theorem Trow206_literal : totalFromRow wRow206 = 399935238046539956134724265564268351521266365230027218864763291675790843200575322165933108422044669076997652746240 := by decide +kernel
theorem Brow206_half : bRow206.take (206/2+1) = List.ofFn (fun i : Fin (206/2+1) => grid0FromRow wRow206 206 i.val) := by decide +kernel
theorem Brow206_reflect : ∀ a : Fin 206, 206/2<a.val → bRow206.getD a.val 0 + bRow206.getD (206-a.val) 0 = Adata 206 - (399935238046539956134724265564268351521266365230027218864763291675790843200575322165933108422044669076997652746240) := by decide +kernel
theorem Brow206_compute : bRow206 = List.ofFn (fun i : Fin 206 => grid0FromRow wRow206 206 i.val) := by
  apply browFromHalf 206 (by decide) bRow206 wRow206 wRow206_compute (by decide) Brow206_half
  rw [←Arow206_compute,Trow206_literal]
  exact Brow206_reflect
theorem Arow207_compute : Adata 207 = grid1FromRow wRow207 := Arow207_standalone
theorem Trow207_literal : totalFromRow wRow207 = -5645699657013154289953727040868446359979908595529571211158024521847476677096627871422349576945831076450748461880 := by decide +kernel
theorem Brow207_half : bRow207.take (207/2+1) = List.ofFn (fun i : Fin (207/2+1) => grid0FromRow wRow207 207 i.val) := by decide +kernel
theorem Brow207_reflect : ∀ a : Fin 207, 207/2<a.val → bRow207.getD a.val 0 + bRow207.getD (207-a.val) 0 = Adata 207 - (-5645699657013154289953727040868446359979908595529571211158024521847476677096627871422349576945831076450748461880) := by decide +kernel
theorem Brow207_compute : bRow207 = List.ofFn (fun i : Fin 207 => grid0FromRow wRow207 207 i.val) := by
  apply browFromHalf 207 (by decide) bRow207 wRow207 wRow207_compute (by decide) Brow207_half
  rw [←Arow207_compute,Trow207_literal]
  exact Brow207_reflect
theorem Arow208_compute : Adata 208 = grid1FromRow wRow208 := Arow208_standalone
theorem Trow208_literal : totalFromRow wRow208 = 215342160832785436743404757389486052519940380283017803874236595013707816611263677932597802993209490879773290905088 := by decide +kernel
theorem Brow208_half : bRow208.take (208/2+1) = List.ofFn (fun i : Fin (208/2+1) => grid0FromRow wRow208 208 i.val) := by decide +kernel
theorem Brow208_reflect : ∀ a : Fin 208, 208/2<a.val → bRow208.getD a.val 0 + bRow208.getD (208-a.val) 0 = Adata 208 - (215342160832785436743404757389486052519940380283017803874236595013707816611263677932597802993209490879773290905088) := by decide +kernel
theorem Brow208_compute : bRow208 = List.ofFn (fun i : Fin 208 => grid0FromRow wRow208 208 i.val) := by
  apply browFromHalf 208 (by decide) bRow208 wRow208 wRow208_compute (by decide) Brow208_half
  rw [←Arow208_compute,Trow208_literal]
  exact Brow208_reflect
#print axioms Arow193_compute
#print axioms Brow208_compute
end ATK.D256Tail.Scaled.LiteralRows
