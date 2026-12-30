import ATK.FinalRootDirect

namespace ATK.FinalRootDirectV2
open ATK.ClosedMathReal

inductive Target where
  | rh | beal | ns | pnp | hodge | bsd | ym

def statement (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Target → Prop
  | .rh => RiemannHypothesis
  | .beal => ATK.Conditional.Beal.BealConjectureQ
  | .ns => NSReal
  | .pnp => ATK.LigacaoPNP.PneNPQ
  | .hodge => ATK.Conditional.Hodge.HodgeConjectureQ H
  | .bsd => ATK.BSDRefinada.ClayBSDCompleto
  | .ym => ATK.Conditional.YangMills.ClayYMQ Y

/-- Model-relative closure only. Hodge/YM fidelity remains external to this theorem. -/
def Closed (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop :=
  ∀ t, statement H Y t

theorem closed_iff (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) :
    Closed H Y ↔ ClosedMathRealAlvo H Y := by
  constructor
  · intro h
    exact ⟨⟨h .rh, h .beal, h .ns, h .pnp, h .bsd⟩, h .hodge, h .ym⟩
  · intro h t
    cases t
    · exact h.1.1
    · exact h.1.2.1
    · exact h.1.2.2.1
    · exact h.1.2.2.2.1
    · exact h.2.1
    · exact h.1.2.2.2.2
    · exact h.2.2

theorem legacy_sufficient {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (h : LacunasQ H Y) :
    Closed H Y := (closed_iff H Y).mpr (closedMath_real h)

/-- Explicit polarity; not itself an audit certificate. Classical choice can
    manufacture a value, so external declaration-level auditing remains necessary. -/
inductive Outcome (P : Prop) : Type where
  | proved : P → Outcome P
  | refuted : (¬ P) → Outcome P

theorem refutation_blocks_closure {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (t : Target) (h : ¬ statement H Y t) : ¬ Closed H Y :=
  fun c => h (c t)

end ATK.FinalRootDirectV2

#print axioms ATK.FinalRootDirectV2.closed_iff
#print axioms ATK.FinalRootDirectV2.legacy_sufficient
#print axioms ATK.FinalRootDirectV2.refutation_blocks_closure
