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

end MCore.GlobalVerification
