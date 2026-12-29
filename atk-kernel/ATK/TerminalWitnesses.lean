import Mathlib.Data.EReal.Basic
import ATK.CadeiaCompleta

/-! Terminal witness interface. No existence claim is made. -/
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

inductive ZeroOrientation where
  | neutral | positiveApproach | negativeApproach

inductive ZeroOrigin where
  | exact | radical | radicalProduct | limit | residual | spectral | dimension | dual

structure StructuredZero where
  orientation : ZeroOrientation
  origin : ZeroOrigin

def StructuredZero.value (_ : StructuredZero) : ℝ≥0∞ := 0

noncomputable def exactResidual (P : Prop) : ℝ≥0∞ := by
  classical
  exact if P then 0 else ⊤

theorem exactResidual_bounds (P : Prop) :
    0 ≤ exactResidual P ∧ exactResidual P ≤ ⊤ :=
  ⟨zero_le _, le_top⟩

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

def ExactTerminalBounds
    (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop :=
  exactResidual (IsEmpty ATK.ForaDaLinha.ZeroFora) ≤ 0 ∧
  exactResidual (∀ a b c x y z, ¬ ATK.Obstrucoes.ObstrucaoBeal a b c x y z) ≤ 0 ∧
  exactResidual (¬ ObstrucaoNS) ≤ 0 ∧
  exactResidual (¬ ObstrucaoPNP) ≤ 0 ∧
  exactResidual (¬ ATK.Obstrucoes.ObstrucaoBSD ATK.BSDRefinada.modeloCompleto) ≤ 0 ∧
  exactResidual (¬ ATK.Obstrucoes.ObstrucaoHodge H) ≤ 0 ∧
  exactResidual (¬ ATK.Obstrucoes.ObstrucaoYM Y) ≤ 0

theorem exactResidual_le_zero (P : Prop) : exactResidual P ≤ 0 ↔ P := by
  rw [← exactResidual_zero P]
  exact ⟨fun h => le_antisymm h (zero_le _), fun h => h.le⟩

theorem witnesses_iff_exactBounds
    (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) :
    Witnesses H Y ↔ ExactTerminalBounds H Y := by
  unfold ExactTerminalBounds
  simp only [exactResidual_le_zero]
  constructor
  · intro w
    exact ⟨w.rh, w.beal, w.ns, w.pnp, w.bsd, w.hodge, w.ym⟩
  · rintro ⟨rh, beal, ns, pnp, bsd, hodge, ym⟩
    exact ⟨rh, beal, ns, pnp, bsd, hodge, ym⟩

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

namespace ATK.TerminalWitnesses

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
    exact ⟨zero_le _, hz.le⟩

end ATK.TerminalWitnesses
#print axioms ATK.TerminalWitnesses.closedZeroBand_residual

namespace ATK.TerminalWitnesses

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

def signedZero : OrderedFrontier EReal := ⟨0, 0, false, false⟩
def signedPositiveInfinity : OrderedFrontier EReal := ⟨⊤, ⊤, false, false⟩
def signedNegativeInfinity : OrderedFrontier EReal := ⟨⊥, ⊥, false, false⟩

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
