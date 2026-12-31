import ATK.FracoesSATMedia
import Mathlib.Data.Fintype.Card

namespace ATK.SATRepeatedLiteralRepair
open Finset
open Classical
noncomputable section

variable {k n : ℕ}

/-- A pattern is realizable exactly when it is constant on each variable fiber. -/
def Consistent (x : Fin k → Fin n) (t : Fin k → Bool) : Prop :=
  ∀ i j, x i = x j → t i = t j

theorem pattern_realizable_iff (x : Fin k → Fin n) (t : Fin k → Bool) :
    (∃ v : Fin n → Bool, ∀ i, v (x i) = t i) ↔ Consistent x t := by
  constructor
  · rintro ⟨v,hv⟩ i j hij
    rw [← hv i, ← hv j, hij]
  · intro h
    let v : Fin n → Bool := fun a =>
      if ha : ∃ i, x i = a then t ha.choose else false
    refine ⟨v, ?_⟩
    intro i
    have hi : ∃ j, x j = x i := ⟨i,rfl⟩
    simp only [v, dif_pos hi]
    exact h hi.choose i hi.choose_spec

abbrev Outside (x : Fin k → Fin n) := {a : Fin n // ¬∃ i, x i = a}

/-- Exact parametrization: the unconstrained bits are the only free bits. -/
def patternFiberEquiv (x : Fin k → Fin n) (t : Fin k → Bool)
    (v0 : Fin n → Bool) (h0 : ∀ i, v0 (x i) = t i) :
    {v : Fin n → Bool // ∀ i, v (x i) = t i} ≃ (Outside x → Bool) where
  toFun v a := v.1 a.1
  invFun g := ⟨fun a => if ha : ∃ i, x i = a then v0 a else g ⟨a,ha⟩,
    by
      intro i
      have hi : ∃ j, x j = x i := ⟨i,rfl⟩
      simp only [dif_pos hi,h0]⟩
  left_inv v := by
    apply Subtype.ext
    funext a
    by_cases ha : ∃ i, x i = a
    · simp only [dif_pos ha]
      obtain ⟨i,rfl⟩ := ha
      exact (h0 i).trans (v.property i).symm
    · simp only [dif_neg ha]
  right_inv g := by
    funext a
    simp only [dif_neg a.property]

theorem card_pattern_exact (x : Fin k → Fin n) (t : Fin k → Bool) :
    (univ.filter (fun v : Fin n → Bool => ∀ i, v (x i) = t i)).card =
      if Consistent x t then 2 ^ Fintype.card (Outside x) else 0 := by
  by_cases h : Consistent x t
  · obtain ⟨v,hv⟩ := (pattern_realizable_iff x t).mpr h
    rw [if_pos h, ← Fintype.card_subtype]
    rw [Fintype.card_congr (patternFiberEquiv x t v hv), Fintype.card_fun, Fintype.card_bool]
  · rw [if_neg h, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact h ((pattern_realizable_iff x t).mp ⟨v,(Finset.mem_filter.mp hv).2⟩)

theorem card_clause_exact (x : Fin k → Fin n) (s : Fin k → Bool) :
    (univ.filter (fun v : Fin n → Bool => ∃ i, v (x i) = s i)).card +
      (if Consistent x (fun i => !s i) then 2 ^ Fintype.card (Outside x) else 0) =
      2 ^ n := by
  have hc : (univ.filter (fun v : Fin n → Bool => ¬ ∃ i, v (x i) = s i)) =
      univ.filter (fun v : Fin n → Bool => ∀ i, v (x i) = !s i) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,not_exists]
    apply forall_congr'
    intro i
    cases v (x i) <;> cases s i <;> decide
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n → Bool))) (fun v => ∃ i, v (x i) = s i)
  rw [hc,card_pattern_exact,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  exact h

/-- If a variable occurs with opposite signs, the clause is always true. -/
theorem repeated_opposite_tautology (x : Fin k → Fin n) (s : Fin k → Bool)
    {i j : Fin k} (hij : x i = x j) (hne : s i ≠ s j) :
    ∀ v : Fin n → Bool, ∃ l, v (x l) = s l := by
  intro v
  by_contra hn
  push_neg at hn
  have h1 := hn i
  have h2 := hn j
  rw [← hij] at h2
  generalize v (x i) = a at h1 h2
  generalize s i = b at h1 hne
  generalize s j = c at h2 hne
  cases a <;> cases b <;> cases c <;> simp_all

/-- The exact seven-eighths assertion is false if the distinct-variable
    condition is simply dropped: three equal literals give probability 1/2. -/
theorem unrestricted_seven_eighths_refuted :
    ¬ ∀ x : Fin 3 → Fin 1, ∀ s : Fin 3 → Bool,
      8 * (univ.filter (fun v : Fin 1 → Bool => ∃ i, v (x i) = s i)).card =
      7 * 2 ^ (1 : ℕ) := by
  intro h
  have h' := h (fun _ => 0) (fun _ => true)
  have hc : (univ.filter (fun v : Fin 1 → Bool => ∃ i : Fin 3, v 0 = true)).card = 1 := by decide
  rw [hc] at h'
  omega


/-- Exact corrected mean for the actual original 3-CNF definition, including
    repeated variables and tautological clauses. No injectivity required. -/
theorem original_mean_with_repetitions {m : ℕ}
    (x : Fin m → Fin 3 → Fin n) (s : Fin m → Fin 3 → Bool) :
    (∑ v : Fin n → Bool, ATK.Fracoes.SATMedia.numSat x s v) +
    (∑ c : Fin m, if Consistent (x c) (fun i => !s c i)
      then 2 ^ Fintype.card (Outside (x c)) else 0) =
    m * 2 ^ n := by
  have e : (∑ v : Fin n → Bool, ATK.Fracoes.SATMedia.numSat x s v) =
      ∑ c : Fin m, (univ.filter (fun v : Fin n → Bool => ∃ l, v (x c l) = s c l)).card := by
    simp only [ATK.Fracoes.SATMedia.numSat, Finset.card_filter]
    exact Finset.sum_comm
  rw [e, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun c _ => card_clause_exact (x c) (s c))]
  simp [Nat.mul_comm]

/-- Exact consumer retained for the original distinct-variable case. -/
theorem original_mean_replay {m : ℕ} (x : Fin m → Fin 3 → Fin n)
    (s : Fin m → Fin 3 → Bool) (h : ∀ c, Function.Injective (x c)) :
    8 * ∑ v : Fin n → Bool, ATK.Fracoes.SATMedia.numSat x s v = 7 * m * 2 ^ n :=
  ATK.Fracoes.SATMedia.media_sete_oitavos x s h

end
end ATK.SATRepeatedLiteralRepair

#print axioms ATK.SATRepeatedLiteralRepair.pattern_realizable_iff
#print axioms ATK.SATRepeatedLiteralRepair.patternFiberEquiv
#print axioms ATK.SATRepeatedLiteralRepair.card_pattern_exact
#print axioms ATK.SATRepeatedLiteralRepair.card_clause_exact
#print axioms ATK.SATRepeatedLiteralRepair.repeated_opposite_tautology
#print axioms ATK.SATRepeatedLiteralRepair.unrestricted_seven_eighths_refuted
#print axioms ATK.SATRepeatedLiteralRepair.original_mean_replay

#print axioms ATK.SATRepeatedLiteralRepair.original_mean_with_repetitions
