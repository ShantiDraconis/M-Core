import ATK.CookLevinNP
import ATK.Oraculo.Folhas20261229
/-!
Exact source replay of ledger rows 1064 and 1808.
- M-Core at 0c60a93d29862674f76c660be1ea3912f1a224d2, ATK/ProducerPropagation.lean.
- -m-core-mathematical-core at 2ecc87add423d67b939a6fb75e943ed8289e5b2f, Formalization/Obligations.lean, explicitly pinned to M-Core 52eb8aa.
- Both historical M-Core pins have the same Conditional/PvsNP, ModeloPNP and LigacaoPNP source blobs.
- The old P and NP definitions are exactly the native EmPClassical and EmNPClassical.
Only the two consumers and their relevant imports are replayed, not unrelated historical RH claims.
No lower-bound producer is inhabited here; the two rows are exact aliases for the one open leaf.
-/
namespace ATK.PassPropagation
theorem forward {P Q : Prop} (p : P) (bridge : P → Q) : Q := bridge p
end ATK.PassPropagation
namespace ATK.ObligationsClosed
theorem B4 : ATK.Conditional.PvsNP.CookLevin ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT :=
  ATK.CookLevinNP.cookLevin
end ATK.ObligationsClosed
namespace ATK.ProducerPropagation
open ATK.PassPropagation
theorem pnp_concrete
    (o : ATK.Conditional.PvsNP.SATNotInP ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT) :
    ATK.Conditional.PvsNP.PneNP ATK.ModeloPNP.modeloPNP :=
  forward o (ATK.Conditional.PvsNP.pvsnp_conditional ATK.ObligationsClosed.B4)
end ATK.ProducerPropagation
namespace MCore.Obligations
abbrev O4 : Prop := ATK.Conditional.PvsNP.SATNotInP ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
theorem pnp_of_O4 : O4 → ATK.Conditional.PvsNP.PneNP ATK.ModeloPNP.modeloPNP :=
  ATK.ProducerPropagation.pnp_concrete
end MCore.Obligations

namespace ATK.HistoricalPNPProducerReplay20261231
open ATK.LigacaoPNP ATK.ModeloPNP ATK.Conditional.PvsNP

/-- The literal historical P and NP predicates are preserved in the current
native model as EmPClassical and EmNPClassical. The SAT encoding and
reduction relation are unchanged. -/
def historicalModel : ComplexityModel.{0} where
  Lang := Linguagem
  P := classePClassical
  NP := classeNPClassical
  Red := Red
  P_subset_NP := by
    rw [classePClassical_eq,classeNPClassical_eq]
    exact P_sub_NP
  P_closed_under_red := by
    intro A B h hB
    exact (emPClassical_iff A).mpr (P_fechada_red h ((emPClassical_iff B).mp hB))

theorem historicalModel_eq : historicalModel = modeloPNP := by
  unfold historicalModel modeloPNP
  congr
  · exact classePClassical_eq
  · exact classeNPClassical_eq

theorem original_1808_iff_1064 :
    MCore.Obligations.O4 ↔ SATNotInP modeloPNP SAT := Iff.rfl

theorem historical_O4_iff_native :
    SATNotInP historicalModel SAT ↔ MCore.Obligations.O4 := by
  change (SAT ∉ classePClassical) ↔ (SAT ∉ classeP)
  rw [classePClassical_eq]

theorem original_1808_consumer_replay (o : SATNotInP historicalModel SAT) :
    PneNP historicalModel := by
  rw [historicalModel_eq]
  exact MCore.Obligations.pnp_of_O4 (historical_O4_iff_native.mp o)

theorem original_1064_consumer_replay (o : MCore.Obligations.O4) :
    PneNP modeloPNP :=
  ATK.ProducerPropagation.pnp_concrete o

theorem original_1808_iff_current_leaf :
    MCore.Obligations.O4 ↔ ATK.Oraculo.SATLengthRecordDivergence :=
  ATK.Oraculo.pnp_iff_native_length_record

theorem original_1064_iff_current_leaf :
    SATNotInP modeloPNP SAT ↔ ATK.Oraculo.SATLengthRecordDivergence :=
  original_1808_iff_current_leaf

#print axioms ATK.PassPropagation.forward
#print axioms ATK.ObligationsClosed.B4
#print axioms ATK.ProducerPropagation.pnp_concrete
#print axioms MCore.Obligations.pnp_of_O4
#print axioms historicalModel
#print axioms historicalModel_eq
#print axioms original_1808_iff_1064
#print axioms historical_O4_iff_native
#print axioms original_1808_consumer_replay
#print axioms original_1064_consumer_replay
#print axioms original_1808_iff_current_leaf
#print axioms original_1064_iff_current_leaf
end ATK.HistoricalPNPProducerReplay20261231
