import ATK.FinalRootSpec

/-!
# Rota direta para FINAL_ROOT (candidata)

A decomposição em LacunasQ é uma rota suficiente, não o único método admissível
para atingir ClosedMathRealAlvo. Esta especificação alternativa exige o alvo
diretamente, sem exigir que a demonstração passe pelos catorze campos históricos.

Não demonstra o alvo, não prova a fidelidade de Hodge/Yang–Mills e não torna
SReal habitado. A equivalência inversa com SReal não é assumida. Os metadados
são parâmetros explícitos que precisam de testemunhas na aplicação real.
-/

namespace ATK.FinalRootDirect

open ATK.FinalRootSpec ATK.ClosedMathReal

abbrev SDirect (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0})
    (c f pr e : Prop) : VerificationSpec where
  Obligation := Unit
  statement := fun _ => ClosedMathRealAlvo H Y
  complete := c
  faithful := f
  provenance := pr
  empiricalValidation := e

theorem direct_target {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} {c f pr e : Prop}
    (r : FINAL_ROOT (SDirect H Y c f pr e)) :
    ClosedMathRealAlvo H Y :=
  r.2.2.2.2.2.2.2 ()

theorem direct_nonempty_iff (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (c f pr e : Prop) :
    Nonempty (FINAL_ROOT (SDirect H Y c f pr e)) ↔
      c ∧ f ∧ pr ∧ e ∧ ClosedMathRealAlvo H Y := by
  constructor
  · rintro ⟨r⟩
    exact ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, direct_target r⟩
  · rintro ⟨hc, hf, hpr, he, hT⟩
    refine ⟨⟨⟨fun _ => True, fun _ _ => False⟩, hc, hf, hpr, he, fun _ => trivial, ?_,
      fun _ => hT⟩⟩
    exact WellFounded.intro fun a => Acc.intro a fun _ h => False.elim h

theorem legacy_implies_direct (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) (c f pr e : Prop)
    (h : Nonempty (FINAL_ROOT (SReal H Y c f pr e))) :
    Nonempty (FINAL_ROOT (SDirect H Y c f pr e)) := by
  obtain ⟨hc, hf, hpr, he, hl⟩ := (final_root_real_nonempty_iff H Y c f pr e).mp h
  exact (direct_nonempty_iff H Y c f pr e).mpr
    ⟨hc, hf, hpr, he, closedMath_real hl⟩

end ATK.FinalRootDirect

#print axioms ATK.FinalRootDirect.direct_target
#print axioms ATK.FinalRootDirect.direct_nonempty_iff
#print axioms ATK.FinalRootDirect.legacy_implies_direct
