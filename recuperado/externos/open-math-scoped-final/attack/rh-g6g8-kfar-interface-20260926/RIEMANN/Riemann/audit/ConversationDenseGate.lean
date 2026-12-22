import Riemann.claims.Claim5_MultiStateWeightedModularDecay
import Riemann.claims.Claim5_RiemannHabitant
import Riemann.claims.Claim5_BalancedMobiusEstermannHabitant
import Riemann.claims.Claim5_ConcreteMobiusVasyuninData
import Riemann.full.MinimalUnconditionalRHCertificate

namespace Riemann.audit

open Riemann.claims
open MCore.RH.NB

-- Compile-time type audit: the same concrete epsilon is consumed by both
-- the certified global majorant and the still-open decay field.
example (delta : ℝ) (N : ℕ) :
    |(concreteMobiusVasyuninData delta).global N| ≤
      concreteBalancedBlockEps delta N :=
  global_abs_le_balancedBlockEps (concreteMobiusVasyuninData delta) N

example (delta : ℝ)
    (h : CONCRETE_BALANCED_MOBIUS_ESTERMANN_DECAY delta) :
    BalancedMobiusEstermannHabitant (concreteMobiusVasyuninData delta) :=
  concreteHabitantOfDecay delta h

example (delta : ℝ)
    (h : CONCRETE_BALANCED_MOBIUS_ESTERMANN_DECAY delta) :
    WEIGHTED_MODULAR_BILINEAR_DECAY (concreteMobiusVasyuninData delta) :=
  concreteDecay_closes_weighted_modular delta h

-- Transport audit: a genuine decay certificate plus the already-frozen
-- SN-to-DN transport yields the direct DN certificate.
example
    {D : NBHilbertData}
    {rho : D.GeneratorFamily}
    (delta : ℝ)
    (T : SNToDNTransport D rho (concreteMobiusVasyuninData delta).global)
    (h : CONCRETE_BALANCED_MOBIUS_ESTERMANN_DECAY delta) :
    DNBoundCertificate D rho :=
  weighted_modular_bilinear_decay_closes_DN T
    (concreteHabitantOfDecay delta h).toWeightedDecay

-- End-to-end conditional type audit.  This deliberately requires both the
-- real decay inhabitant and the independent endpoint bridge.
example
    {D : NBHilbertData}
    {rho : D.GeneratorFamily}
    (delta : ℝ)
    (T : SNToDNTransport D rho (concreteMobiusVasyuninData delta).global)
    (h : CONCRETE_BALANCED_MOBIUS_ESTERMANN_DECAY delta)
    (B : Riemann.full.EndpointBridge
      (weighted_modular_bilinear_decay_closes_DN T
        (concreteHabitantOfDecay delta h).toWeightedDecay).toVanishingProducer) :
    Riemann.full.RiemannHypothesis :=
  Riemann.full.FINAL_PROOF
    (weighted_modular_bilinear_decay_closes_DN T
      (concreteHabitantOfDecay delta h).toWeightedDecay).toVanishingProducer
    B

#print axioms Riemann.claims.BalancedDyadicBlock.contribution_sq_le_energy
#print axioms Riemann.claims.global_eq_sum_block_contributions
#print axioms Riemann.claims.global_abs_le_balancedBlockEps
#print axioms Riemann.claims.BalancedMobiusEstermannHabitant.closes_weighted_modular_decay
#print axioms Riemann.claims.concreteDecay_closes_weighted_modular
#print axioms Riemann.claims.RiemannHabitant.kfar_vanishes
#print axioms Riemann.full.FINAL_PROOF

end Riemann.audit
