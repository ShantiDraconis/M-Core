-- Illustration for paper I, Section "Proof/refutation transfer". Lean 4.35.0, core only.
-- Shows that, with the standard axioms, an Outcome exists for every proposition,
-- so the mere existence of a TerminalWitness carries no mathematical information.
inductive Outcome (P : Prop) : Type
  | proved : P → Outcome P
  | refuted : (P → False) → Outcome P

open Classical in
noncomputable def anyOutcome (P : Prop) : Outcome P :=
  if h : P then .proved h else .refuted h

def TerminalWitness (P : Fin 7 → Prop) : Type := (i : Fin 7) → Outcome (P i)

noncomputable def anyTerminal (P : Fin 7 → Prop) : TerminalWitness P :=
  fun i => anyOutcome (P i)

theorem outcome_nonempty (P : Prop) : Nonempty (Outcome P) := ⟨anyOutcome P⟩

#print axioms anyTerminal
#print axioms outcome_nonempty
