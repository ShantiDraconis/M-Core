import ATK.Reformulacoes
import ATK.ProducerAnalytic
import ATK.ZeroClasses.LagariasHadamard
import ATK.ZeroClasses.LiCompleto
import Main

/-!
External RH transports. The root witness comes from grh-lean, not a new ATK
proof. Each consumer uses a theorem with the exact type of its parameter.
The independent research route remains open. New wrappers require kernel
revalidation on the pinned Mathlib/GRH environment.
-/
open ATK.Conditional.Riemann ATK.BaseRiemannXi Filter Topology

namespace ATK.RecoveredExternalRHConsequences

theorem lagarias_input :
    ∀ s : ℂ, 1 / 2 < s.re → riemannXi s ≠ 0 →
      0 ≤ ATK.ZeroClasses.Lagarias.Lg s :=
  ATK.ZeroClasses.LagariasHadamard.positividade_iff_RH.mpr _root_.riemannHypothesis

theorem li_input :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ ATK.ZeroClasses.LiCompleto.lam n :=
  ATK.ZeroClasses.LiCompleto.rh_iff_li.mp _root_.riemannHypothesis

theorem residual_input :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∃ c : Fin N → ℝ, residualSq N c < e :=
  ATK.Reformulacoes.rh_iff_residuo.mp _root_.riemannHypothesis

theorem lagarias_consumer : RiemannHypothesis :=
  ATK.ZeroClasses.Lagarias.positividade_implica_RH lagarias_input

theorem li_consumer : RiemannHypothesis :=
  ATK.ZeroClasses.LiCompleto.RH_of_lam_nonneg li_input

theorem residual_consumer : RiemannHypothesis :=
  ATK.ProducerAnalytic.rh_of_arbitrarily_small_residual residual_input

#print axioms lagarias_input
#print axioms li_input
#print axioms residual_input
#print axioms lagarias_consumer
#print axioms li_consumer
#print axioms residual_consumer

end ATK.RecoveredExternalRHConsequences
