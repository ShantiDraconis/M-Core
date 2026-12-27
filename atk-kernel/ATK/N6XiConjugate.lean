import ATK.N6ConjugateOrder
import ATK.BaseRiemannXi
namespace ATK.N6XiConjugate
open ATK.BaseRiemannXi
open scoped ComplexConjugate

theorem xi_order_finite (z : ℂ) : analyticOrderAt riemannXi z ≠ ⊤ := by
  have ha : AnalyticOnNhd ℂ riemannXi Set.univ := fun w _ => differentiable_riemannXi.analyticAt w
  intro htop
  have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ (0:ℂ))
  rw [riemannXi_zero] at hz
  norm_num at hz

theorem xi_conjugate_order (z : ℂ) :
    analyticOrderNatAt riemannXi (conj z) = analyticOrderNatAt riemannXi z :=
  ATK.N6ConjugateOrder.conjugate_order_nat riemannXi z riemannXi_conj
    (differentiable_riemannXi.analyticAt z)
    (differentiable_riemannXi.analyticAt (conj z)) (xi_order_finite z)

end ATK.N6XiConjugate
#print axioms ATK.N6XiConjugate.xi_conjugate_order

#print axioms ATK.N6XiConjugate.xi_order_finite
