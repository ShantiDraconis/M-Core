import ATK.D256Tail.FiberIntegerCompute
import ATK.D256Tail.LiteralWData00
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem wRow001_compute : wRow001 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 1) := by decide +kernel
theorem wRow002_compute : wRow002 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 2) := by decide +kernel
theorem wRow003_compute : wRow003 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 3) := by decide +kernel
theorem wRow004_compute : wRow004 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 4) := by decide +kernel
theorem wRow005_compute : wRow005 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 5) := by decide +kernel
theorem wRow006_compute : wRow006 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 6) := by decide +kernel
theorem wRow007_compute : wRow007 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 7) := by decide +kernel
theorem wRow008_compute : wRow008 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 8) := by decide +kernel
theorem wRow009_compute : wRow009 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 9) := by decide +kernel
theorem wRow010_compute : wRow010 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 10) := by decide +kernel
theorem wRow011_compute : wRow011 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 11) := by decide +kernel
theorem wRow012_compute : wRow012 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 12) := by decide +kernel
theorem wRow013_compute : wRow013 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 13) := by decide +kernel
theorem wRow014_compute : wRow014 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 14) := by decide +kernel
theorem wRow015_compute : wRow015 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 15) := by decide +kernel
theorem wRow016_compute : wRow016 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 16) := by decide +kernel
#print axioms wRow001_compute
#print axioms wRow016_compute
end ATK.D256Tail.Scaled.LiteralRows
