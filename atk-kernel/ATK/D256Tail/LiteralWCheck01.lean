import ATK.D256Tail.FiberIntegerCompute
import ATK.D256Tail.LiteralWData01
namespace ATK.D256Tail.Scaled.LiteralRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem wRow017_compute : wRow017 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 17) := by decide +kernel
theorem wRow018_compute : wRow018 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 18) := by decide +kernel
theorem wRow019_compute : wRow019 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 19) := by decide +kernel
theorem wRow020_compute : wRow020 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 20) := by decide +kernel
theorem wRow021_compute : wRow021 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 21) := by decide +kernel
theorem wRow022_compute : wRow022 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 22) := by decide +kernel
theorem wRow023_compute : wRow023 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 23) := by decide +kernel
theorem wRow024_compute : wRow024 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 24) := by decide +kernel
theorem wRow025_compute : wRow025 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 25) := by decide +kernel
theorem wRow026_compute : wRow026 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 26) := by decide +kernel
theorem wRow027_compute : wRow027 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 27) := by decide +kernel
theorem wRow028_compute : wRow028 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 28) := by decide +kernel
theorem wRow029_compute : wRow029 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 29) := by decide +kernel
theorem wRow030_compute : wRow030 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 30) := by decide +kernel
theorem wRow031_compute : wRow031 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 31) := by decide +kernel
theorem wRow032_compute : wRow032 = List.ofFn (fun i : Fin 256 => computeW (i.val+1) 32) := by decide +kernel
#print axioms wRow017_compute
#print axioms wRow032_compute
end ATK.D256Tail.Scaled.LiteralRows
