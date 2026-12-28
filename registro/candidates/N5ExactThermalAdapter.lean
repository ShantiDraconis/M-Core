/- SOURCE-ONLY candidate: requires Lean 4.35 replay with original ATK imports.
   Do not count these declarations as certified until that replay succeeds. -/
import ATK.N5ShiftedIteration
import ATK.N6Montagem

open Complex Filter Topology Metric

namespace ATK.N5ExactThermalAdapter

theorem H_growth (t : ℝ) (z : ℂ) :
    ‖ATK.DBN.H t z‖ ≤ 160 * Real.exp (t^2+2/3*‖z‖*Real.sqrt ‖z‖) := by
  simpa only [ATK.DBN.H, ATK.DBN.peso] using
    (ATK.N5SubquadraticGrowth.integral_growth ATK.XiPhi.Phi
      (fun u hu => ATK.XiCresc.Phi_cota hu) t z)

theorem shifted_scheme (s : ℝ) {d : ℝ} (hd : 0 ≤ d) (z0 : ℂ) (r : ℝ) :
    TendstoUniformlyOn
      (fun n : ℕ => (ATK.N6Montagem.Mfun (Real.sqrt (2*d/n)))^[n] (ATK.DBN.H s))
      (ATK.DBN.H (s+d)) atTop (closedBall z0 r) := by
  simpa only [ATK.N6Montagem.Mfun, ATK.N5ShiftedWeights.shiftAverage,
    ATK.N5ShiftedWeights.transform, ATK.N5ShiftedWeights.W, ATK.DBN.H, ATK.DBN.peso] using
    (ATK.N5ShiftedWeights.shifted_heat_scheme ATK.XiPhi.Phi
      ATK.XiCresc.continuousOn_Phi (fun u hu => ATK.XiCresc.Phi_cota hu) s hd z0 r)

#print axioms H_growth
#print axioms shifted_scheme
end ATK.N5ExactThermalAdapter
