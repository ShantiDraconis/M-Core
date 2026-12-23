import ATK.Coexistence
import ATK.ResidualIntervalClosure
import ATK.InhabitationFrontier
import ATK.UniversalNonCircularity
import ATK.TerminalObligationAudit

/-! Unified evidence entrypoint. Source declarations are reused, not duplicated.
Structural closure is not terminal resolution. The terminal registry is authoritative
only as a record of obligations, not as a proof of their mathematical status.
-/
namespace Shanti.UnifiedEvidence

abbrev Witness := Shanti.Inhabitation.Witness

structure FixedBilateral (P Hpos Hneg : Prop) where
  positive : Hpos → P
  negative : Hneg → ¬ P

theorem incompatible {P A B : Prop} (d : FixedBilateral P A B) :
    ¬ (A ∧ B) := fun h => d.negative h.2 (d.positive h.1)

def extract {P A B : Prop} (d : FixedBilateral P A B)
    (h : PSum A B) : Witness P :=
  match h with
  | .inl a => .inl (d.positive a)
  | .inr b => .inr (d.negative b)

theorem doubleNegCoverage {P A B : Prop} (d : FixedBilateral P A B)
    (h : ¬ (¬ A ∧ ¬ B)) : ¬ (Witness P → False) :=
  fun k => h ⟨fun a => k (.inl (d.positive a)),
               fun b => k (.inr (d.negative b))⟩

-- Unconditional logical theorem, not an inhabitant of Witness P.
theorem logicalFrontier (P : Prop) : ¬ (Witness P → False) :=
  Shanti.Inhabitation.witness_not_uninhabited P

def assembleFamily {I : Type} {P A B : I → Prop}
    (d : ∀ i, FixedBilateral (P i) (A i) (B i))
    (h : ∀ i, PSum (A i) (B i)) : ∀ i, Witness (P i) :=
  fun i => extract (d i) (h i)

-- Actual existing partial mathematical root, with fixed residuals.
noncomputable def existingPartialRoot :
    ATK.Coexistence.FINAL_ROOT_MATH ATK.Coexistence.specSeteParcial :=
  ATK.Coexistence.finalRootMathParcial

-- Explicitly retain the seven-problem obligation ledger.
abbrev terminalLedger := MCore.Terminal.obrigacoes

#print axioms incompatible
#print axioms extract
#print axioms doubleNegCoverage
#print axioms logicalFrontier
#print axioms assembleFamily
#print axioms existingPartialRoot
#print axioms Shanti.NonCircularity.no_cycle
#print axioms Shanti.ResidualInterval.extractPositive
#print axioms Shanti.ResidualInterval.extractNegative
#print axioms MCore.Terminal.nenhuma_fechada
end Shanti.UnifiedEvidence
