import Mathlib.Basic.ENNReal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import ATK.CadeiaCompleta
import ATK.RiemannConcrete
import ATK.NecessidadeRH

/-! Terminal witness interface. No existence claim is made. -/
open scoped ENNReal

namespace ATK.TerminalWitnesses

open ATK.CadeiaCompleta

structure Witnesses (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop where
  rh : IsEmpty ATK.ForaDaLinha.ZeroFora
  beal : ∀ a b c x y z, ¬ ATK.Obstrucoes.ObstrucaoBeal a b c x y z
  ns : ¬ ObstrucaoNS
  pnp : ¬ ObstrucaoPNP
  bsd : ¬ ATK.Obstrucoes.ObstrucaoBSD ATK.BSDRefinada.modeloCompleto
  hodge : ¬ ATK.Obstrucoes.ObstrucaoHodge H
  ym : ¬ ATK.Obstrucoes.ObstrucaoYM Y

theorem assemble {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (w : Witnesses H Y) : SemObstrucoes H Y :=
  ⟨⟨w.rh, w.beal, w.ns, w.pnp, w.bsd⟩, w.hodge, w.ym⟩

theorem terminal {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (p : Pontes H Y) (w : Witnesses H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  (final_root_iff_sem_obstrucoes hE hC c f pr e).mpr
    ⟨hc, hf, hp, he, p, assemble w⟩

end ATK.TerminalWitnesses

#print axioms ATK.TerminalWitnesses.assemble
#print axioms ATK.TerminalWitnesses.terminal

/-! Exact boundary encoding of the original propositions. This is not an
    independent producer: the reverse bridge requires the zero equality. -/
namespace ATK.TerminalWitnesses
open ATK.CadeiaCompleta


/-- The original terminal zero now requires actual signed-limit or exact-zero
    evidence. No bare pair of tags can manufacture a zero value. -/
abbrev StructuredZero := ATK.OrientedZero.OrientedRealZero

noncomputable def StructuredZero.value (z : StructuredZero) : ℝ := z.scalar

theorem StructuredZero.value_zero (z : StructuredZero) : z.value = 0 :=
  ATK.OrientedZero.OrientedRealZero.scalar_vanishes z

#print axioms StructuredZero.value_zero

/-- Legacy logical projection solely for compatibility; it is not used by
    ExactTerminalBounds and does not represent an unknown numeric residual. -/
noncomputable def exactResidual (P : Prop) : ℝ≥0∞ := by
  classical
  exact if P then 0 else ⊤

theorem exactResidual_bounds (P : Prop) :
    0 ≤ exactResidual P ∧ exactResidual P ≤ ⊤ :=
  ⟨bot_le, le_top⟩

theorem exactResidual_zero (P : Prop) : exactResidual P = 0 ↔ P := by
  classical
  by_cases h : P <;> simp [exactResidual, h]

theorem exactResidual_infinity (P : Prop) : exactResidual P = ⊤ ↔ ¬ P := by
  classical
  by_cases h : P <;> simp [exactResidual, h]

theorem exactResidual_dual (P : Prop) :
    (exactResidual P)⁻¹ = exactResidual (¬ P) := by
  classical
  by_cases h : P <;> simp [exactResidual, h]


/-- Genuine Navier–Stokes failure data on the original classical model. -/
structure NSFailure where
  ν : ℝ
  viscosity : 0 < ν
  u₀ : SchwartzMap ATK.LigacaoNS.E3 ATK.LigacaoNS.E3
  divergenceFree : ∀ x, ATK.LigacaoNS.div u₀ x = 0
  failure : ¬ ∃ U P, ATK.LigacaoNS.SolucaoGlobal ν u₀ U P

theorem nsFailure_empty_iff : IsEmpty NSFailure ↔ ¬ ObstrucaoNS := by
  constructor
  · rintro h ⟨ν,hν,u,hdiv,hfail⟩
    exact h.false ⟨ν,hν,u,hdiv,hfail⟩
  · intro h
    exact ⟨fun w => h ⟨w.ν,w.viscosity,w.u₀,w.divergenceFree,w.failure⟩⟩

/-- Direct witnesses for the actual seven domains: the five zero
    residuals carry their own origin and equality, P≠NP and Yang–Mills
    require their own positive margins, not an arbitrary proof indicator. -/
def ExactTerminalBounds
    (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop :=
  ATK.OrientedZero.QualifiedZero .cardinal (ENat.card ATK.ForaDaLinha.ZeroFora) ∧
  ATK.OrientedZero.QualifiedZero .diofantine (ATK.Obstrucoes.witnessCount ATK.Obstrucoes.BealWitness) ∧
  ATK.OrientedZero.QualifiedZero .energetic (ENat.card NSFailure) ∧
  0 < ATK.Obstrucoes.pnpResidualCard ATK.ModeloPNP.modeloPNP ∧
  ATK.OrientedZero.QualifiedZero .arithmeticRank
    (ATK.Obstrucoes.witnessCount (ATK.Obstrucoes.BSDWitness ATK.BSDRefinada.modeloCompleto)) ∧
  ATK.OrientedZero.QualifiedZero .algebraicCycle (ATK.Conditional.Hodge.hodgeDefect H) ∧
  ATK.Conditional.YangMills.ClayYM Y

theorem exactResidual_le_zero (P : Prop) : exactResidual P ≤ 0 ↔ P := by
  constructor
  · intro h
    exact (exactResidual_zero P).mp (le_antisymm h bot_le)
  · intro h
    exact ((exactResidual_zero P).mpr h).le

theorem witnesses_iff_exactBounds
    (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) :
    Witnesses H Y ↔ ExactTerminalBounds H Y := by

  unfold ExactTerminalBounds
  have hRH : ATK.OrientedZero.QualifiedZero .cardinal (ENat.card ATK.ForaDaLinha.ZeroFora) ↔
      IsEmpty ATK.ForaDaLinha.ZeroFora := by
    rw [ATK.OrientedZero.qualified_iff,ENat.card_eq_zero_iff_empty]
  have hBeal : ATK.OrientedZero.QualifiedZero .diofantine
      (ATK.Obstrucoes.witnessCount ATK.Obstrucoes.BealWitness) ↔
      ∀ a b c x y z, ¬ ATK.Obstrucoes.ObstrucaoBeal a b c x y z :=
    (ATK.OrientedZero.qualified_iff _ _).trans
      (ATK.Obstrucoes.beal_count_zero.symm.trans ATK.Obstrucoes.beal_iff_sem_obstrucao)
  have hNS : ATK.OrientedZero.QualifiedZero .energetic (ENat.card NSFailure) ↔ ¬ ObstrucaoNS := by
    rw [ATK.OrientedZero.qualified_iff,ENat.card_eq_zero_iff_empty,nsFailure_empty_iff]
  have hPNP : 0 < ATK.Obstrucoes.pnpResidualCard ATK.ModeloPNP.modeloPNP ↔ ¬ ObstrucaoPNP :=
    (ATK.Obstrucoes.pnpResidualCard_positive_iff _).trans
      ((ATK.Termos.PNP.exato ATK.CookLevinNP.cookLevin).symm)
  have hBSD : ATK.OrientedZero.QualifiedZero .arithmeticRank
      (ATK.Obstrucoes.witnessCount (ATK.Obstrucoes.BSDWitness ATK.BSDRefinada.modeloCompleto)) ↔
      ¬ ATK.Obstrucoes.ObstrucaoBSD ATK.BSDRefinada.modeloCompleto :=
    (ATK.OrientedZero.qualified_iff _ _).trans
      ((ATK.Obstrucoes.bsd_count_zero _).symm.trans (ATK.Obstrucoes.bsd_iff_sem_obstrucao _))
  have hHodge : ATK.OrientedZero.QualifiedZero .algebraicCycle
      (ATK.Conditional.Hodge.hodgeDefect H) ↔ ¬ ATK.Obstrucoes.ObstrucaoHodge H :=
    ATK.Obstrucoes.hodge_iff_sem_obstrucao H
  have hYM : ATK.Conditional.YangMills.ClayYM Y ↔ ¬ ATK.Obstrucoes.ObstrucaoYM Y :=
    ATK.Obstrucoes.ym_iff_sem_obstrucao Y
  rw [hRH,hBeal,hNS,hPNP,hBSD,hHodge,hYM]
  constructor
  · intro w
    exact ⟨w.rh,w.beal,w.ns,w.pnp,w.bsd,w.hodge,w.ym⟩
  · rintro ⟨rh,beal,ns,pnp,bsd,hodge,ym⟩
    exact ⟨rh,beal,ns,pnp,bsd,hodge,ym⟩

theorem terminalExact {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (p : Pontes H Y) (w : ExactTerminalBounds H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  terminal hE hC hc hf hp he p ((witnesses_iff_exactBounds H Y).mpr w)

end ATK.TerminalWitnesses

#print axioms ATK.TerminalWitnesses.exactResidual_dual
#print axioms ATK.TerminalWitnesses.witnesses_iff_exactBounds
#print axioms ATK.TerminalWitnesses.terminalExact
open Filter Topology
namespace ATK.TerminalWitnesses

/-- Preserve the actual trajectory when passing a structured zero to the
    hyperreal domain. An exact tag becomes its constant value. -/
noncomputable def StructuredZero.traceHyperreal : StructuredZero → ℝ*
  | .exact z => Hyperreal.ofSeq (fun _ => z.value)
  | .fromPositive p => Hyperreal.ofSeq p.trace
  | .fromNegative n => Hyperreal.ofSeq n.trace

theorem StructuredZero.traceHyperreal_infinitesimal (z : StructuredZero) :
    z.traceHyperreal.Tendsto (𝓝 (0:ℝ)) := by
  cases z with
  | exact a =>
    change (Hyperreal.ofSeq fun _ => a.value).Tendsto (𝓝 (0:ℝ))
    rw [a.vanishes]
    exact Hyperreal.tendsto_ofSeq.mpr tendsto_const_nhds
  | fromPositive p =>
    exact ATK.OrientedZero.positive_hyperreal_infinitesimal p
  | fromNegative n =>
    exact ATK.OrientedZero.negative_hyperreal_infinitesimal n

theorem structured_positive_hyperreal (p : ATK.OrientedZero.PositiveApproach) :
    (0:ℝ*) < (StructuredZero.traceHyperreal (.fromPositive p)) ∧
    ((StructuredZero.traceHyperreal (.fromPositive p))⁻¹).Tendsto (atTop : Filter ℝ) :=
  ⟨ATK.OrientedZero.positive_hyperreal_strict p,
    ATK.OrientedZero.positive_hyperreal_inverse_actual_atTop p⟩

theorem structured_negative_hyperreal (n : ATK.OrientedZero.NegativeApproach) :
    StructuredZero.traceHyperreal (.fromNegative n) < (0:ℝ*) ∧
    ((StructuredZero.traceHyperreal (.fromNegative n))⁻¹).Tendsto (atBot : Filter ℝ) :=
  ⟨ATK.OrientedZero.negative_hyperreal_strict n,
    ATK.OrientedZero.negative_hyperreal_inverse_actual_atBot n⟩

#print axioms StructuredZero.traceHyperreal_infinitesimal
#print axioms structured_positive_hyperreal
#print axioms structured_negative_hyperreal
end ATK.TerminalWitnesses

namespace ATK.TerminalWitnesses
open ATK.CadeiaCompleta

/-- Replace the RH residual input with its concrete compression producer.
    The remaining six inputs retain their original domain semantics. -/
def IntegratedProducerBounds
    (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop :=
  ATK.RiemannConcrete.CompressionUnbounded ∧
  ATK.OrientedZero.QualifiedZero .diofantine (ATK.Obstrucoes.witnessCount ATK.Obstrucoes.BealWitness) ∧
  ATK.OrientedZero.QualifiedZero .energetic (ENat.card NSFailure) ∧
  0 < ATK.Obstrucoes.pnpResidualCard ATK.ModeloPNP.modeloPNP ∧
  ATK.OrientedZero.QualifiedZero .arithmeticRank
    (ATK.Obstrucoes.witnessCount (ATK.Obstrucoes.BSDWitness ATK.BSDRefinada.modeloCompleto)) ∧
  ATK.OrientedZero.QualifiedZero .algebraicCycle (ATK.Conditional.Hodge.hodgeDefect H) ∧
  ATK.Conditional.YangMills.ClayYM Y

/-- Direct global consumer with an explicit independently supplied RH transport.
    The transport is not asserted by this interface. -/
theorem terminalIntegrated
    {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (p : Pontes H Y)
    (transport : ATK.RiemannConcrete.CompressionUnbounded →
      ATK.OrientedZero.QualifiedZero .cardinal (ENat.card ATK.ForaDaLinha.ZeroFora))
    (w : IntegratedProducerBounds H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  terminalExact hE hC hc hf hp he p ⟨transport w.1, w.2⟩

#print axioms terminalIntegrated
end ATK.TerminalWitnesses

namespace ATK.TerminalWitnesses
open ATK.CadeiaCompleta

/-- Discharge the transport premise using the existing classical criterion.
    The arithmetic compression producer itself remains open. -/
theorem compressionTransport
    (h : ATK.RiemannConcrete.CompressionUnbounded) :
    ATK.OrientedZero.QualifiedZero .cardinal (ENat.card ATK.ForaDaLinha.ZeroFora) := by
  rw [ATK.OrientedZero.qualified_iff, ENat.card_eq_zero_iff_empty]
  exact ATK.ForaDaLinha.riemann_iff_vazio.mp
    (ATK.NecessidadeRH.rh_iff_DN.mpr (ATK.RiemannConcrete.compression_to_O1 h))

theorem terminalIntegratedDirect
    {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (p : Pontes H Y) (w : IntegratedProducerBounds H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  terminalIntegrated hE hC hc hf hp he p compressionTransport w

#print axioms compressionTransport
#print axioms terminalIntegratedDirect
end ATK.TerminalWitnesses
