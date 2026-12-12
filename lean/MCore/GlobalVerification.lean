import Mathlib

namespace MCore.GlobalVerification

structure ProofIndex where
  Obligation : Type
  Valid : Obligation → Prop

def FINAL_ROOT (I : ProofIndex) : ProofIndex := I
def VERIFIED (I : ProofIndex) : Prop := ∀ p : I.Obligation, I.Valid p
def OPEN (I : ProofIndex) : Prop := ∃ p : I.Obligation, ¬ I.Valid p

theorem final_root_verified_iff (I : ProofIndex) :
    VERIFIED (FINAL_ROOT I) ↔ (∀ p : I.Obligation, I.Valid p) := Iff.rfl

theorem verified_excludes_open (I : ProofIndex)
    (h : VERIFIED I) : ¬ OPEN I := by
  intro hOpen
  obtain ⟨p, hp⟩ := hOpen
  exact hp (h p)

theorem no_open_implies_verified (I : ProofIndex)
    (h : ¬ OPEN I) : VERIFIED I := by
  classical
  intro p
  by_contra hp
  exact h ⟨p, hp⟩

theorem global_closure (I : ProofIndex) :
    VERIFIED (FINAL_ROOT I) ↔ ¬ OPEN I :=
  ⟨verified_excludes_open I, no_open_implies_verified I⟩

theorem unresolved_blocks_verification (I : ProofIndex)
    (p : I.Obligation) (hp : ¬ I.Valid p) :
    ¬ VERIFIED (FINAL_ROOT I) := by
  intro h
  exact hp (h p)

#print axioms global_closure
#print axioms unresolved_blocks_verification


/-- Fixed terminal coverage; Harappan is a separate empirical obligation. -/
inductive RequiredLane where
  | riemann | beal | navierStokes | hodge | pVsNP | bsd | yangMills | harappan
  deriving DecidableEq

/-- The specification must be fixed independently of candidate evidence. -/
structure VerificationSpec where
  Obligation : Type
  required : RequiredLane → Obligation
  statement : Obligation → Prop
  complete : Prop
  faithful : Prop
  provenance : Prop
  empiricalValidation : Prop

structure UniversalIndex (S : VerificationSpec) where
  covered : S.Obligation → Prop
  dependency : S.Obligation → S.Obligation → Prop

def VERIFIED_INDEX {S : VerificationSpec} (I : UniversalIndex S) : Prop :=
  S.complete ∧ S.faithful ∧ S.provenance ∧ S.empiricalValidation ∧
  (∀ p, I.covered p) ∧ WellFounded I.dependency ∧
  (∀ p, S.statement p)

namespace V2

def FINAL_ROOT (S : VerificationSpec) : Type :=
  { I : UniversalIndex S // VERIFIED_INDEX I }

theorem terminal_sound {S : VerificationSpec} (r : FINAL_ROOT S)
    (lane : RequiredLane) : S.statement (S.required lane) :=
  r.property.2.2.2.2.2.2 (S.required lane)

theorem coverage_sound {S : VerificationSpec} (r : FINAL_ROOT S)
    (p : S.Obligation) : r.val.covered p :=
  r.property.2.2.2.2.1 p

theorem missing_terminal_blocks {S : VerificationSpec} (lane : RequiredLane)
    (h : ¬ S.statement (S.required lane)) : IsEmpty (FINAL_ROOT S) :=
  ⟨fun r => h (terminal_sound r lane)⟩

theorem missing_coverage_blocks {S : VerificationSpec} (I : UniversalIndex S)
    (p : S.Obligation) (h : ¬ I.covered p) : ¬ VERIFIED_INDEX I :=
  fun v => h (v.2.2.2.2.1 p)

theorem dependency_sound {S : VerificationSpec} (r : FINAL_ROOT S) :
    WellFounded r.val.dependency :=
  r.property.2.2.2.2.2.1

end V2

#print axioms V2.terminal_sound
#print axioms V2.missing_terminal_blocks
#print axioms V2.dependency_sound

end MCore.GlobalVerification
