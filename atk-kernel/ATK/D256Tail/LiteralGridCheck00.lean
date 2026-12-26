import ATK.D256Tail.GridRowCompute
import ATK.D256Tail.LiteralWData00
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem Arow001_compute : Adata 1 = grid1FromRow wRow001 := by decide +kernel
theorem Brow001_compute : bRow001 = List.ofFn (fun i : Fin 1 => grid0FromRow wRow001 1 i.val) := by decide +kernel
theorem Arow002_compute : Adata 2 = grid1FromRow wRow002 := by decide +kernel
theorem Brow002_compute : bRow002 = List.ofFn (fun i : Fin 2 => grid0FromRow wRow002 2 i.val) := by decide +kernel
theorem Arow003_compute : Adata 3 = grid1FromRow wRow003 := by decide +kernel
theorem Brow003_compute : bRow003 = List.ofFn (fun i : Fin 3 => grid0FromRow wRow003 3 i.val) := by decide +kernel
theorem Arow004_compute : Adata 4 = grid1FromRow wRow004 := by decide +kernel
theorem Brow004_compute : bRow004 = List.ofFn (fun i : Fin 4 => grid0FromRow wRow004 4 i.val) := by decide +kernel
theorem Arow005_compute : Adata 5 = grid1FromRow wRow005 := by decide +kernel
theorem Brow005_compute : bRow005 = List.ofFn (fun i : Fin 5 => grid0FromRow wRow005 5 i.val) := by decide +kernel
theorem Arow006_compute : Adata 6 = grid1FromRow wRow006 := by decide +kernel
theorem Brow006_compute : bRow006 = List.ofFn (fun i : Fin 6 => grid0FromRow wRow006 6 i.val) := by decide +kernel
theorem Arow007_compute : Adata 7 = grid1FromRow wRow007 := by decide +kernel
theorem Brow007_compute : bRow007 = List.ofFn (fun i : Fin 7 => grid0FromRow wRow007 7 i.val) := by decide +kernel
theorem Arow008_compute : Adata 8 = grid1FromRow wRow008 := by decide +kernel
theorem Brow008_compute : bRow008 = List.ofFn (fun i : Fin 8 => grid0FromRow wRow008 8 i.val) := by decide +kernel
theorem Arow009_compute : Adata 9 = grid1FromRow wRow009 := by decide +kernel
theorem Brow009_compute : bRow009 = List.ofFn (fun i : Fin 9 => grid0FromRow wRow009 9 i.val) := by decide +kernel
theorem Arow010_compute : Adata 10 = grid1FromRow wRow010 := by decide +kernel
theorem Brow010_compute : bRow010 = List.ofFn (fun i : Fin 10 => grid0FromRow wRow010 10 i.val) := by decide +kernel
theorem Arow011_compute : Adata 11 = grid1FromRow wRow011 := by decide +kernel
theorem Brow011_compute : bRow011 = List.ofFn (fun i : Fin 11 => grid0FromRow wRow011 11 i.val) := by decide +kernel
theorem Arow012_compute : Adata 12 = grid1FromRow wRow012 := by decide +kernel
theorem Brow012_compute : bRow012 = List.ofFn (fun i : Fin 12 => grid0FromRow wRow012 12 i.val) := by decide +kernel
theorem Arow013_compute : Adata 13 = grid1FromRow wRow013 := by decide +kernel
theorem Brow013_compute : bRow013 = List.ofFn (fun i : Fin 13 => grid0FromRow wRow013 13 i.val) := by decide +kernel
theorem Arow014_compute : Adata 14 = grid1FromRow wRow014 := by decide +kernel
theorem Brow014_compute : bRow014 = List.ofFn (fun i : Fin 14 => grid0FromRow wRow014 14 i.val) := by decide +kernel
theorem Arow015_compute : Adata 15 = grid1FromRow wRow015 := by decide +kernel
theorem Brow015_compute : bRow015 = List.ofFn (fun i : Fin 15 => grid0FromRow wRow015 15 i.val) := by decide +kernel
theorem Arow016_compute : Adata 16 = grid1FromRow wRow016 := by decide +kernel
theorem Brow016_compute : bRow016 = List.ofFn (fun i : Fin 16 => grid0FromRow wRow016 16 i.val) := by decide +kernel
#print axioms Arow001_compute
#print axioms Brow016_compute
end ATK.D256Tail.Scaled.LiteralRows
