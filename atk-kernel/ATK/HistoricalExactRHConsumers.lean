import ATK.HurwitzJensen
import ATK.ZeroClasses.Regions
import ATK.Reformulacoes
import ATK.ProducerAnalytic

namespace ATK.HistoricalExactRHConsumers
theorem jensen_input (h : RiemannHypothesis) :
    type_of% (ATK.Hurwitz.rh_iff_jensen0.mp h) :=
  ATK.Hurwitz.rh_iff_jensen0.mp h
theorem jensen_consumer (h : RiemannHypothesis) : RiemannHypothesis :=
  ATK.Hurwitz.rh_de_jensen (jensen_input h)
theorem right_region_input (h : RiemannHypothesis) :
    ∀ s ∈ ATK.ZeroClasses.Regions.ZR, False :=
  Set.eq_empty_iff_forall_notMem.mp
    (ATK.ZeroClasses.Regions.ZL_vazio_iff_ZR.mp
      (ATK.ZeroClasses.Regions.rh_iff_ZL.mp h))
theorem residual_input (h : RiemannHypothesis) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∃ c : Fin N → ℝ,
      ATK.Conditional.Riemann.residualSq N c < e :=
  ATK.Reformulacoes.rh_iff_residuo.mp h
theorem residual_consumer (h : RiemannHypothesis) : RiemannHypothesis :=
  ATK.ProducerAnalytic.rh_of_arbitrarily_small_residual (residual_input h)
#print axioms jensen_input
#print axioms jensen_consumer
#print axioms right_region_input
#print axioms residual_input
#print axioms residual_consumer
end ATK.HistoricalExactRHConsumers

