import Mathlib.Data.EReal.Basic
import ATK.AccumulatedTolerance
import ATK.RiemannConcrete
import ATK.NecessidadeRH
import Mathlib.Basic.ENNReal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import ATK.CadeiaCompleta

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
  ATK.Conditional.YangMills.ClayYMQ Y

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
      (ATK.Obstrucoes.beal_count_zero.symm.trans
        (ATK.Conditional.Beal.beal_iff_classical.trans ATK.Obstrucoes.beal_iff_sem_obstrucao))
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
    ATK.Obstrucoes.hodge_iff_sem_obstrucaoQ H
  have hYM : ATK.Conditional.YangMills.ClayYMQ Y ↔ ¬ ATK.Obstrucoes.ObstrucaoYM Y :=
    ATK.Obstrucoes.ym_iff_sem_obstrucaoQ Y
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

theorem structured_exact_hyperreal (a : ATK.OrientedZero.TaggedZero) :
    StructuredZero.traceHyperreal (.exact a) = (0 : ℝ*) := by
  change Hyperreal.ofSeq (fun _ => a.value) = (0 : ℝ*)
  rw [a.vanishes]
  rfl

theorem structured_positive_hyperreal_ne_zero (p : ATK.OrientedZero.PositiveApproach) :
    StructuredZero.traceHyperreal (.fromPositive p) ≠ (0 : ℝ*) :=
  ne_of_gt (structured_positive_hyperreal p).1

theorem structured_negative_hyperreal_ne_zero (n : ATK.OrientedZero.NegativeApproach) :
    StructuredZero.traceHyperreal (.fromNegative n) ≠ (0 : ℝ*) :=
  ne_of_lt (structured_negative_hyperreal n).1

theorem structured_hyperreal_zero_iff (z : StructuredZero) :
    z.traceHyperreal = (0 : ℝ*) ↔ ∃ a : ATK.OrientedZero.TaggedZero, z = .exact a := by
  cases z with
  | exact a =>
    exact ⟨fun _ => ⟨a, rfl⟩, fun _ => structured_exact_hyperreal a⟩
  | fromPositive p =>
    constructor
    · intro h
      exact (structured_positive_hyperreal_ne_zero p h).elim
    · rintro ⟨a, h⟩
      cases h
  | fromNegative n =>
    constructor
    · intro h
      exact (structured_negative_hyperreal_ne_zero n h).elim
    · rintro ⟨a, h⟩
      cases h

end ATK.TerminalWitnesses
#print axioms ATK.TerminalWitnesses.structured_hyperreal_zero_iff


namespace ATK.TerminalWitnesses

theorem structured_positive_reciprocal_product (p : ATK.OrientedZero.PositiveApproach) :
    let e := StructuredZero.traceHyperreal (.fromPositive p)
    e * e⁻¹ = 1 := by
  dsimp only
  exact mul_inv_cancel₀ (structured_positive_hyperreal_ne_zero p)

theorem structured_negative_reciprocal_product (n : ATK.OrientedZero.NegativeApproach) :
    let e := StructuredZero.traceHyperreal (.fromNegative n)
    e * e⁻¹ = 1 := by
  dsimp only
  exact mul_inv_cancel₀ (structured_negative_hyperreal_ne_zero n)

theorem structured_opposite_sides_distinct (p : ATK.OrientedZero.PositiveApproach)
    (n : ATK.OrientedZero.NegativeApproach) :
    StructuredZero.traceHyperreal (.fromNegative n) <
      StructuredZero.traceHyperreal (.fromPositive p) :=
  lt_trans (structured_negative_hyperreal n).1 (structured_positive_hyperreal p).1

end ATK.TerminalWitnesses
#print axioms ATK.TerminalWitnesses.structured_positive_reciprocal_product
#print axioms ATK.TerminalWitnesses.structured_negative_reciprocal_product
#print axioms ATK.TerminalWitnesses.structured_opposite_sides_distinct



open scoped ENNReal
namespace ATK.TerminalWitnesses

/-- Discrete exact-zero boundary, valid even when the obstruction count is infinite. -/
theorem qualified_cardinal_threshold (q : ATK.OrientedZero.ZeroQuality) (n : ENat) :
    ATK.OrientedZero.QualifiedZero q n ↔ n < 1 :=
  (ATK.OrientedZero.qualified_iff q n).trans Order.lt_one_iff.symm

theorem positive_cardinal_threshold (n : ENat) : 0 < n ↔ 1 ≤ n := by
  rw [Order.one_le_iff_ne_zero,pos_iff_ne_zero]

/-- The exact original counts and physical margin, without any guessed
    scalar value. The closed discrete zero is expressed by a strict
    cardinal threshold, and the two separation margins retain positivity. -/
theorem exactBounds_iff_cardinal_margins
    (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :
    ExactTerminalBounds H Y ↔
      ENat.card ATK.ForaDaLinha.ZeroFora < 1 ∧
      ATK.Obstrucoes.witnessCount ATK.Obstrucoes.BealWitness < 1 ∧
      ENat.card NSFailure < 1 ∧
      1 ≤ ATK.Obstrucoes.pnpResidualCard ATK.ModeloPNP.modeloPNP ∧
      ATK.Obstrucoes.witnessCount (ATK.Obstrucoes.BSDWitness ATK.BSDRefinada.modeloCompleto) < 1 ∧
      ATK.Conditional.Hodge.hodgeDefect H < 1 ∧
      (∀ G, Y.CompactSimple G → 0 < ATK.Conditional.YangMills.physicalGapMargin Y G) := by
  unfold ExactTerminalBounds ATK.Conditional.YangMills.ClayYMQ
  simp only [qualified_cardinal_threshold,positive_cardinal_threshold]

/-- Transport these exact boundaries directly to the existing terminal
    consumer. No equality is required as an additional premise. -/
theorem terminal_of_cardinal_margins
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (p : ATK.CadeiaCompleta.Pontes H Y)
    (rh : ENat.card ATK.ForaDaLinha.ZeroFora < 1)
    (beal : ATK.Obstrucoes.witnessCount ATK.Obstrucoes.BealWitness < 1)
    (ns : ENat.card NSFailure < 1)
    (pnp : 1 ≤ ATK.Obstrucoes.pnpResidualCard ATK.ModeloPNP.modeloPNP)
    (bsd : ATK.Obstrucoes.witnessCount (ATK.Obstrucoes.BSDWitness ATK.BSDRefinada.modeloCompleto) < 1)
    (hodge : ATK.Conditional.Hodge.hodgeDefect H < 1)
    (ym : ∀ G, Y.CompactSimple G → 0 < ATK.Conditional.YangMills.physicalGapMargin Y G) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  terminalExact hE hC hc hf hp he p
    ((exactBounds_iff_cardinal_margins H Y).mpr ⟨rh,beal,ns,pnp,bsd,hodge,ym⟩)

#print axioms qualified_cardinal_threshold
#print axioms positive_cardinal_threshold
#print axioms exactBounds_iff_cardinal_margins
#print axioms terminal_of_cardinal_margins

/-- The actual variational infimum and cardinal obstruction share the exact
    terminal boundary; nonnegativity is already an unconditional theorem. -/
theorem rh_cardinal_iff_variational_boundary :
    ENat.card ATK.ForaDaLinha.ZeroFora < 1 ↔
      (⨅ N, ATK.Conditional.Riemann.DN N) ≤ 0 := by
  rw [Order.lt_one_iff,ENat.card_eq_zero_iff_empty,
    ← ATK.ForaDaLinha.riemann_iff_vazio,ATK.NecessidadeRH.rh_iff_iInf_DN]
  exact ⟨fun h => h.le,fun h => le_antisymm h (le_ciInf ATK.Conditional.Riemann.DN_nonneg)⟩

/-- BSD's count boundary splits into the exact integer distance and
    the distinct refined-formula obligation, on every actual model curve. -/
theorem bsd_cardinal_iff_rank_and_formula
    (M : ATK.Conditional.BSD.BSDModel.{0}) :
    ATK.Obstrucoes.witnessCount (ATK.Obstrucoes.BSDWitness M) < 1 ↔
      ∀ E, ATK.Obstrucoes.rankDistance (M.analyticRank E) (M.rank E) < 1 ∧ M.RefinedFormula E := by
  rw [Order.lt_one_iff, ← ATK.Obstrucoes.bsd_count_zero,
    ATK.Obstrucoes.bsd_iff_sem_obstrucaoQ]
  unfold ATK.Obstrucoes.ObstrucaoBSDQ
  constructor
  · intro h E
    constructor
    · by_contra hn
      exact h ⟨E,Or.inl (by omega)⟩
    · by_contra hn
      exact h ⟨E,Or.inr hn⟩
  · rintro h ⟨E,hE|hE⟩
    · have hh := (h E).1
      omega
    · exact hE (h E).2

#print axioms rh_cardinal_iff_variational_boundary
#print axioms bsd_cardinal_iff_rank_and_formula
end ATK.TerminalWitnesses
#print axioms ATK.TerminalWitnesses.structured_exact_hyperreal
#print axioms ATK.TerminalWitnesses.structured_positive_hyperreal_ne_zero
#print axioms ATK.TerminalWitnesses.structured_negative_hyperreal_ne_zero
open Filter Topology
namespace ATK.TerminalWitnesses

/-- A discrete extended-natural residual has an exact one-unit gap.
    Unlike a real-valued oriented infinitesimal, convergence to zero
    forces every sufficiently late cardinal value to be exactly zero.
    The infinite cardinal is not coerced to zero. -/
theorem discrete_cardinal_trace_tendsto_iff_eventually_exact (r : ℕ → ENat) :
    Tendsto r atTop (𝓝 (0 : ENat)) ↔ ∀ᶠ n in atTop, r n = 0 := by
  constructor
  · intro h
    have hsmall := h.eventually (Iio_mem_nhds (show (0:ENat)<1 by norm_num))
    filter_upwards [hsmall] with n hn
    exact Order.lt_one_iff.mp hn
  · intro h
    exact tendsto_const_nhds.congr' (by filter_upwards [h] with n hn; exact hn.symm)

#print axioms discrete_cardinal_trace_tendsto_iff_eventually_exact

/-- For increasing obstruction counts (for example a finite exhaustion),
    no earlier nonzero cardinal can disappear into a limiting infinitesimal. -/
theorem monotone_cardinal_trace_tendsto_iff_all_exact (r : ℕ → ENat) (hr : Monotone r) :
    Tendsto r atTop (𝓝 (0 : ENat)) ↔ ∀ n, r n = 0 := by
  constructor
  · intro h n
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((discrete_cardinal_trace_tendsto_iff_eventually_exact r).mp h)
    have hh := hr (le_max_left n N)
    rw [hN (max n N) (le_max_right n N)] at hh
    exact le_antisymm hh bot_le
  · intro h
    rw [show r = (fun _ => 0) from funext h]
    exact tendsto_const_nhds

#print axioms monotone_cardinal_trace_tendsto_iff_all_exact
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
  ATK.Conditional.YangMills.ClayYMQ Y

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

/-- The transport required by the integrated consumer is already
    supplied by the actual variational-cardinal bridge. -/
theorem compression_qualified_cardinal
    (h : ATK.RiemannConcrete.CompressionUnbounded) :
    ATK.OrientedZero.QualifiedZero .cardinal (ENat.card ATK.ForaDaLinha.ZeroFora) :=
  (qualified_cardinal_threshold .cardinal _).mpr
    (rh_cardinal_iff_variational_boundary.mpr
      (ATK.RiemannConcrete.compression_to_terminal_residual h).le)

/-- The original global target now needs no independently supplied RH
    transport argument. The genuine compression producer remains open. -/
theorem terminalIntegrated_proved_transport
    {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (p : Pontes H Y) (w : IntegratedProducerBounds H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  terminalIntegrated hE hC hc hf hp he p compression_qualified_cardinal w

#print axioms compression_qualified_cardinal
#print axioms terminalIntegrated_proved_transport
end ATK.TerminalWitnesses

namespace ATK.TerminalWitnesses
open Filter Topology
open ATK.RiemannConcrete

/-- Positive unlimited hyperreal class, not an equality with an ordinal,
    an extended-real endpoint, or a numerical truncation. -/
theorem compression_unbounded_iff_positive_unlimited_class :
    CompressionUnbounded ↔
      ∀ H : (↑(hyperfilter ℕ) : Filter ℕ).Germ ℕ,
        H.Tendsto atTop →
        0 < (H.map compressionPartialSum : ℝ*) ∧
          ArchimedeanClass.mk (H.map compressionPartialSum : ℝ*) < 0 := by
  rw [compression_unbounded_iff_hyperinteger_atTop]
  constructor
  · intro h H hH
    exact Hyperreal.tendsto_atTop_iff.mp (h H hH)
  · intro h H hH
    exact Hyperreal.tendsto_atTop_iff.mpr (h H hH)

/-- Existing actual RH cardinal transport instantiated by the proved
    correspondence to the extended-real supremum. The supremum value
    itself remains the independent arithmetic obligation. -/
theorem compression_extended_sup_to_qualified_cardinal
    (h : (⨆ N : ℕ, (compressionPartialSum N : EReal)) = ⊤) :
    ATK.OrientedZero.QualifiedZero .cardinal (ENat.card ATK.ForaDaLinha.ZeroFora) :=
  compression_qualified_cardinal (compression_unbounded_iff_extended_sup.mpr h)

#print axioms compression_unbounded_iff_positive_unlimited_class
#print axioms compression_extended_sup_to_qualified_cardinal
end ATK.TerminalWitnesses

namespace ATK.TerminalWitnesses
open Filter Topology
open ATK.Conditional.Riemann ATK.RiemannConcrete
open scoped BigOperators

/-- Recover the already certified accumulated-budget law for the actual
    sequence of variational defects. The exact zero branch is treated
    separately and never divided by zero. -/
theorem compression_unbounded_iff_exact_residual :
    CompressionUnbounded ↔ (⨅ n, DN n) = 0 := by
  refine ⟨compression_to_terminal_residual,?_⟩
  intro hzero
  by_cases hp : ∀ n, 0 < DN n
  · have heq : ∀ n, exactCompression n = MCore.Accumulated.drop DN n := by
      intro n
      unfold exactCompression MCore.Accumulated.drop
      rw [if_neg (hp n).ne']
      field_simp [(hp n).ne'] <;> ring
    have heqb : ∀ N, compressionPartialSum N = MCore.Accumulated.budget DN N := by
      intro N
      unfold compressionPartialSum MCore.Accumulated.budget
      exact Finset.sum_congr rfl (fun n _ => heq n)
    intro B
    by_contra hb
    have hbound : BddAbove (Set.range (MCore.Accumulated.budget DN)) := by
      refine ⟨B,?_⟩
      rintro _ ⟨N,rfl⟩
      rw [← heqb]
      exact le_of_not_gt (fun ht => hb ⟨N,ht⟩)
    obtain ⟨e,he,hef⟩ :=
      (MCore.Accumulated.bounded_budget_iff hp DN_antitoneQ).mp hbound
    have hh : e ≤ ⨅ n, DN n := le_ciInf hef
    linarith
  · push_neg at hp
    obtain ⟨m,hm⟩ := hp
    have hz : DN m = 0 := le_antisymm hm (DN_nonneg m)
    have htail : ∀ k, compressionPartialSum (m+k) =
        compressionPartialSum m + (k:ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show m+(k+1)=m+k+1 by omega, compressionPartialSum_step, ih]
        have hz' := DN_exact_zero_persists hz (Nat.le_add_right m k)
        unfold exactCompression
        rw [if_pos hz']
        push_cast
        ring
    intro B
    obtain ⟨k,hk⟩ := exists_nat_gt (B-compressionPartialSum m)
    refine ⟨m+k,?_⟩
    change B < compressionPartialSum (m+k)
    rw [htail]
    linarith

#print axioms compression_unbounded_iff_exact_residual
end ATK.TerminalWitnesses

namespace ATK.TerminalWitnesses
open ATK.RiemannConcrete
open Filter Topology

/-- Fidelity in both directions to the classical Riemann endpoint. No
    assertion of the value of the unbounded supremum is made here. -/
theorem rh_iff_compression_extended_sup :
    RiemannHypothesis ↔
      (⨆ N : ℕ, (compressionPartialSum N : EReal)) = ⊤ :=
  ATK.NecessidadeRH.rh_iff_iInf_DN.trans
    (compression_unbounded_iff_exact_residual.symm.trans
      compression_unbounded_iff_extended_sup)

#print axioms rh_iff_compression_extended_sup
end ATK.TerminalWitnesses


/-! Compatibility-preserving recovery from the earlier experimental branch. Historical zero tags do not manufacture witnesses. -/
namespace ATK.TerminalWitnesses
inductive ZeroOrientation where
  | neutral | positiveApproach | negativeApproach

inductive ZeroOrigin where
  | exact | radical | radicalProduct | limit | residual | spectral | dimension | dual


end ATK.TerminalWitnesses
namespace ATK.TerminalWitnesses
open ATK.CadeiaCompleta

/-- Evidence state, distinct from the extended numerical value. -/
inductive ExactEvidence (P : Prop) : Type where
  | undetermined
  | proven (h : P)
  | refuted (h : ¬ P)

inductive ExactBoundaryKind where
  | zeroExact | zeroPositiveLimit | zeroNegativeLimit
  | zeroRadical | zeroCardinality | zeroResidual | zeroVacuum
  | positiveFinite | positiveInfinity | negativeInfinity
  | indeterminateZeroOverZero | indeterminateInfinityOverInfinity
  | indeterminateZeroTimesInfinity | indeterminateInfinityMinusInfinity
  | indeterminateZeroPowerZero | indeterminateOnePowerInfinity
  | indeterminateInfinityPowerZero

def ExactEvidence.toOption {P : Prop} : ExactEvidence P → Option Bool
  | .undetermined => none
  | .proven _ => some true
  | .refuted _ => some false

theorem evidence_sound {P : Prop} (e : ExactEvidence P) :
    e.toOption = some true → P := by
  cases e <;> simp [ExactEvidence.toOption, *]

theorem evidence_refutation_sound {P : Prop} (e : ExactEvidence P) :
    e.toOption = some false → ¬ P := by
  cases e <;> simp [ExactEvidence.toOption, *]

structure ExactWitnessEvidence
    (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) where
  rh : ExactEvidence (IsEmpty ATK.ForaDaLinha.ZeroFora)
  beal : ExactEvidence (∀ a b c x y z, ¬ ATK.Obstrucoes.ObstrucaoBeal a b c x y z)
  ns : ExactEvidence (¬ ObstrucaoNS)
  pnp : ExactEvidence (¬ ObstrucaoPNP)
  bsd : ExactEvidence (¬ ATK.Obstrucoes.ObstrucaoBSD ATK.BSDRefinada.modeloCompleto)
  hodge : ExactEvidence (¬ ATK.Obstrucoes.ObstrucaoHodge H)
  ym : ExactEvidence (¬ ATK.Obstrucoes.ObstrucaoYM Y)

theorem ExactWitnessEvidence.certify
    {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (e : ExactWitnessEvidence H Y)
    (hr : e.rh.toOption = some true)
    (hb : e.beal.toOption = some true)
    (hn : e.ns.toOption = some true)
    (hp : e.pnp.toOption = some true)
    (hd : e.bsd.toOption = some true)
    (hh : e.hodge.toOption = some true)
    (hy : e.ym.toOption = some true) : Witnesses H Y :=
  ⟨evidence_sound e.rh hr, evidence_sound e.beal hb,
   evidence_sound e.ns hn, evidence_sound e.pnp hp,
   evidence_sound e.bsd hd, evidence_sound e.hodge hh,
   evidence_sound e.ym hy⟩

end ATK.TerminalWitnesses

#print axioms ATK.TerminalWitnesses.ExactWitnessEvidence.certify

namespace ATK.TerminalWitnesses
open ATK.CadeiaCompleta

def ClosedZeroBand (r : ℝ≥0∞) : Prop := 0 ≤ r ∧ r ≤ 0

theorem closedZeroBand_sound {r : ℝ≥0∞} (h : ClosedZeroBand r) : r = 0 :=
  le_antisymm h.2 h.1

theorem closedZeroBand_residual (P : Prop) :
    ClosedZeroBand (exactResidual P) ↔ P := by
  constructor
  · intro h
    exact (exactResidual_zero P).mp (closedZeroBand_sound h)
  · intro h
    have hz := (exactResidual_zero P).mpr h
    exact ⟨zero_le, hz.le⟩

end ATK.TerminalWitnesses
#print axioms ATK.TerminalWitnesses.closedZeroBand_residual

namespace ATK.TerminalWitnesses
open ATK.CadeiaCompleta

structure OrderedFrontier (α : Type*) where
  lower : α
  upper : α
  lowerOpen : Bool
  upperOpen : Bool

def OrderedFrontier.Holds {α : Type*} [Preorder α]
    (F : OrderedFrontier α) (x : α) : Prop :=
  (if F.lowerOpen then F.lower < x else F.lower ≤ x) ∧
  (if F.upperOpen then x < F.upper else x ≤ F.upper)

def zeroFrontier : OrderedFrontier ℝ≥0∞ := ⟨0, 0, false, false⟩
def finiteFrontier : OrderedFrontier ℝ≥0∞ := ⟨0, ⊤, false, true⟩
def positiveFrontier : OrderedFrontier ℝ≥0∞ := ⟨0, ⊤, true, false⟩

theorem zeroFrontier_iff (x : ℝ≥0∞) :
    zeroFrontier.Holds x ↔ ClosedZeroBand x := by
  rfl

theorem finiteFrontier_iff (x : ℝ≥0∞) :
    finiteFrontier.Holds x ↔ x < ⊤ := by
  simp [finiteFrontier, OrderedFrontier.Holds]

theorem positiveFrontier_iff (x : ℝ≥0∞) :
    positiveFrontier.Holds x ↔ 0 < x := by
  simp [positiveFrontier, OrderedFrontier.Holds]

theorem nested_frontier_width {l l' x u' u : ℝ}
    (hl : l ≤ l') (hx : l' ≤ x) (hy : x ≤ u') (hu : u' ≤ u) :
    0 ≤ u' - l' ∧ u' - l' ≤ u - l := by
  constructor <;> linarith

end ATK.TerminalWitnesses
#print axioms ATK.TerminalWitnesses.nested_frontier_width

namespace ATK.TerminalWitnesses
open ATK.CadeiaCompleta

/-- A boundary with actual order evidence, not a numerical placeholder. -/
structure CertifiedFrontier (α : Type*) [Preorder α] where
  value : α
  frontier : OrderedFrontier α
  evidence : frontier.Holds value

/-- Unknown values retain their admissible region without asserting existence. -/
inductive FrontierState (α : Type*) [Preorder α] where
  | unresolved (region : OrderedFrontier α)
  | resolved (certificate : CertifiedFrontier α)
  | excluded (region : OrderedFrontier α) (proof : ∀ x, ¬ region.Holds x)

noncomputable def signedZero : OrderedFrontier EReal := ⟨0, 0, false, false⟩
noncomputable def signedPositiveInfinity : OrderedFrontier EReal := ⟨⊤, ⊤, false, false⟩
noncomputable def signedNegativeInfinity : OrderedFrontier EReal := ⟨⊥, ⊥, false, false⟩

theorem signedZero_sound (x : EReal) (h : signedZero.Holds x) : x = 0 :=
  le_antisymm h.2 h.1

theorem signedPositiveInfinity_sound (x : EReal)
    (h : signedPositiveInfinity.Holds x) : x = ⊤ :=
  le_antisymm h.2 h.1

theorem signedNegativeInfinity_sound (x : EReal)
    (h : signedNegativeInfinity.Holds x) : x = ⊥ :=
  le_antisymm h.2 h.1

theorem naturalZeroBand_sound (n : ℕ) (h : 0 ≤ n ∧ n < 1) : n = 0 := by
  omega

/-- Transport certified inclusive bounds along a monotone map. -/
theorem transport_closed_bounds {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β) (hf : Monotone f) {l x u : α}
    (hl : l ≤ x) (hu : x ≤ u) : f l ≤ f x ∧ f x ≤ f u :=
  ⟨hf hl, hf hu⟩

end ATK.TerminalWitnesses
#print axioms ATK.TerminalWitnesses.transport_closed_bounds



/-! Compatibility-preserving recovery from the earlier experimental branch. Historical zero tags do not manufacture witnesses. -/
namespace ATK.TerminalWitnesses
open ATK.CadeiaCompleta
/-- Discharge the transport premise using the existing classical criterion.
    The arithmetic compression producer itself remains open. -/
theorem compressionTransport
    (h : ATK.RiemannConcrete.CompressionUnbounded) :
    ATK.OrientedZero.QualifiedZero .cardinal (ENat.card ATK.ForaDaLinha.ZeroFora) := compression_qualified_cardinal h

theorem terminalIntegratedDirect
    {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (p : Pontes H Y) (w : IntegratedProducerBounds H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  terminalIntegrated hE hC hc hf hp he p compressionTransport w
end ATK.TerminalWitnesses

namespace ATK.TerminalWitnesses
open ATK.CadeiaCompleta

/-- Mathematical endpoint only. No metadata or reverse bridge is needed
once all seven full obstruction witnesses are actually inhabited. -/
theorem alvo_de_witnesses
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (w : Witnesses H Y) : ATK.ClosedMathReal.ClosedMathRealAlvo H Y :=
  alvo_iff_sem_obstrucoes_proved_modularidade.mpr (assemble w)

/-- Same original root, not a weaker model: modularidade, B6 and B5
are populated by the already supplied actual obstruction witnesses. -/
theorem terminalReduced
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (hYM : ATK.Termos.YM.ponteB7 Y) (w : Witnesses H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  terminal hE hC hc hf hp he (pontes_de_sem_obstrucoes hYM (assemble w)) w

theorem terminalExactReduced
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (hYM : ATK.Termos.YM.ponteB7 Y) (w : ExactTerminalBounds H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  terminalReduced hE hC hc hf hp he hYM ((witnesses_iff_exactBounds H Y).mpr w)

theorem terminalIntegratedReduced
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (hYM : ATK.Termos.YM.ponteB7 Y) (w : IntegratedProducerBounds H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  terminalExactReduced hE hC hc hf hp he hYM ⟨compression_qualified_cardinal w.1,w.2⟩

/-- Numerical exact thresholds feed the actual mathematical endpoint
without unused reverse transports, preserving the original witnesses. -/
theorem alvo_de_exactBounds
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (w : ExactTerminalBounds H Y) : ATK.ClosedMathReal.ClosedMathRealAlvo H Y :=
  alvo_de_witnesses ((witnesses_iff_exactBounds H Y).mpr w)

end ATK.TerminalWitnesses

#print axioms ATK.TerminalWitnesses.alvo_de_witnesses
#print axioms ATK.TerminalWitnesses.terminalReduced
#print axioms ATK.TerminalWitnesses.terminalExactReduced
#print axioms ATK.TerminalWitnesses.terminalIntegratedReduced
#print axioms ATK.TerminalWitnesses.alvo_de_exactBounds
