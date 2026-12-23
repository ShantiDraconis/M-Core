import Mathlib
import ATK.FinalRootSpec

namespace ATK.ResidualFiniteClosure

theorem no_unresolved_iff {P : Type*} [Fintype P] (Q : P → Prop)
    [DecidablePred Q] :
    (Finset.univ.filter (fun p => ¬ Q p)).card = 0 ↔ ∀ p, Q p := by
  classical
  rw [Finset.card_eq_zero]
  constructor
  · intro h p
    by_contra hn
    have hm : p ∈ Finset.univ.filter (fun p => ¬ Q p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    rw [h] at hm
    simpa using hm
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (Finset.mem_filter.mp hp).2 (h p)

theorem residual_sum_zero {P : Type*} [Fintype P]
    (D : P → ℝ) (hn : ∀ p, 0 ≤ D p) :
    (∑ p, D p) = 0 ↔ ∀ p, D p = 0 := by
  classical
  constructor
  · intro h p
    have hb : D p ≤ ∑ q, D q :=
      Finset.single_le_sum (fun q _ => hn q) (Finset.mem_univ p)
    rw [h] at hb
    exact le_antisymm hb (hn p)
  · intro h
    simp [h]

open ATK.FinalRootSpec

theorem fixed_index_terminal {S : VerificationSpec} (I : UniversalIndex S)
    (hc : S.complete) (hf : S.faithful) (hp : S.provenance)
    (he : S.empiricalValidation) (ho : ∀ p, I.covered p)
    (hd : WellFounded I.dependency) :
    VERIFIED_INDEX I ↔ ∀ p, S.statement p := by
  constructor
  · intro h
    exact h.2.2.2.2.2.2
  · intro h
    exact ⟨hc, hf, hp, he, ho, hd, h⟩

end ATK.ResidualFiniteClosure

#print axioms ATK.ResidualFiniteClosure.no_unresolved_iff
#print axioms ATK.ResidualFiniteClosure.residual_sum_zero
#print axioms ATK.ResidualFiniteClosure.fixed_index_terminal
