import ATK.GramExato

open Filter Topology
namespace ATK.RHThresholdGain
open ATK.Conditional.Riemann

def ThresholdGain : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ N, ε ≤ DN N → ∃ M > N, DN M ≤ DN N - δ

theorem gain_iff_zero : ThresholdGain ↔ Tendsto DN atTop (𝓝 0) :=
  (ATK.GramExato.tende_zero_iff_ganho DN ATK.RiemannConcrete.DN_antitone ATK.Conditional.Riemann.DN_nonneg).symm

theorem rh_of_gain (h : ThresholdGain) : RiemannHypothesis :=
  ATK.BaezDuarteBridge.baezDuarteCriterion (gain_iff_zero.mp h)

/-- Dissipation criterion, with no logarithmic rate assumption. -/
theorem gain_iff_dissipation :
    ThresholdGain ↔ HasSum (fun n => DN n - DN (n+1)) (DN 0) :=
  gain_iff_zero.trans ATK.RiemannConcrete.O1_iff_dissipacao.symm

end ATK.RHThresholdGain

#print axioms ATK.RHThresholdGain.gain_iff_zero
#print axioms ATK.RHThresholdGain.rh_of_gain
#print axioms ATK.RHThresholdGain.gain_iff_dissipation
