import MCore.Real.CanonicalFinalProof
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Basic

namespace MCore.Real.CanonicalFinalProof.ClockRepair

/-- Least monotone majorant, computed by a finite prefix scan. -/
def prefixClock (T : TimeBound) : TimeBound
  | 0 => T 0
  | n+1 => max (prefixClock T n) (T (n+1))

theorem prefixClock_dominates (T : TimeBound) (n : Nat) :
    T n ≤ prefixClock T n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => exact Nat.le_max_right _ _

theorem prefixClock_monotone (T : TimeBound) : Monotone (prefixClock T) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Nat.le_max_left _ _

theorem prefixClock_least (T U : TimeBound) (hU : Monotone U)
    (h : ∀ n, T n ≤ U n) (n : Nat) : prefixClock T n ≤ U n := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    exact max_le (ih.trans (hU (Nat.le_succ n))) (h (n+1))

theorem prefixClock_poly (T : TimeBound) (h : PolynomialTimeBound T) :
    PolynomialTimeBound (prefixClock T) := by
  obtain ⟨c,e,h⟩ := h
  refine ⟨c,e,?_⟩
  apply prefixClock_least
  · intro a b hab
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) e)
  · exact h

/-- Increasing fuel after halting preserves the entire configuration, not just
the acceptance bit. This uses the historical evaluator, which stops at halt. -/
theorem run_stable_of_halted {S A : Type} (M : TM S A)
    (x : Configuration S A) (n k : Nat)
    (h : M.HaltsWithin n x) : M.run (n+k) x = M.run n x := by
  induction n generalizing x with
  | zero =>
    simp only [TM.HaltsWithin, TM.run] at h
    simp only [Nat.zero_add, TM.run]
    cases k with
    | zero => rfl
    | succ k => simp [TM.run,h]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [TM.HaltsWithin, TM.run] at h
    simp only [TM.run]
    by_cases hh : M.halting x.state = true
    · simp [hh]
    · simp [hh] at h ⊢
      exact ih (M.step x) h

theorem run_stable_of_le {S A : Type} (M : TM S A)
    (x : Configuration S A) (n m : Nat) (hne : n ≤ m)
    (h : M.HaltsWithin n x) : M.run m x = M.run n x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hne
  exact run_stable_of_halted M x n k h

def normalizeClock (M : PolyDTMCandidate) : PolyDTMCandidate :=
  { M with timeBound := prefixClock M.timeBound
           time_poly := prefixClock_poly M.timeBound M.time_poly }

theorem normalized_monotone (M : PolyDTMCandidate) :
    Monotone (normalizeClock M).timeBound :=
  prefixClock_monotone M.timeBound

theorem normalized_preserves_correctAt (M : PolyDTMCandidate)
    (L : BitLanguage) (x : BitString) (h : M.CorrectAt L x) :
    (normalizeClock M).CorrectAt L x := by
  change M.machine.HaltsWithin (M.timeBound x.length) (initialTMConfig M.machine x) ∧ _ at h
  have hr := run_stable_of_le M.machine (initialTMConfig M.machine x)
    (M.timeBound x.length) (prefixClock M.timeBound x.length)
    (prefixClock_dominates _ _) h.1
  change M.machine.HaltsWithin (prefixClock M.timeBound x.length) (initialTMConfig M.machine x) ∧ _
  refine ⟨?_,?_⟩
  · unfold TM.HaltsWithin
    rw [hr]
    exact h.1
  · change M.accepting (M.machine.run (prefixClock M.timeBound x.length) (initialTMConfig M.machine x)).state = true ↔ L x
    rw [hr]
    exact h.2

def MonotoneUniversalFailure (L : BitLanguage) : Prop :=
  ∀ M : PolyDTMCandidate, Monotone M.timeBound →
    ∃ x : BitString, ¬ M.CorrectAt L x

/-- The corrected lower-bound target is equivalent to the original canonical
target. No universal monotonicity hypothesis is needed. -/
theorem monotone_failure_iff (L : BitLanguage) :
    MonotoneUniversalFailure L ↔ UniversalFailure L := by
  constructor
  · intro H M
    obtain ⟨x,hx⟩ := H (normalizeClock M) (normalized_monotone M)
    exact ⟨x, fun h => hx (normalized_preserves_correctAt M L x h)⟩
  · intro H M _
    exact H M

theorem monotone_failure_implies_not_in_p (L : BitLanguage)
    (H : MonotoneUniversalFailure L) : ¬ InP L :=
  universal_failure_implies_not_in_p ((monotone_failure_iff L).mp H)

theorem monotone_failure_closes_original (L : BitLanguage)
    (hNP : InNP L) (H : MonotoneUniversalFailure L) : PneqNP :=
  target_failure_implies_p_ne_np hNP ((monotone_failure_iff L).mp H)

/-- Every successful candidate can be enlarged to a literal polynomial clock,
not just to a monotone oracle. The new clock is computable in its size input. -/
def replaceClock (M : PolyDTMCandidate) (c e : Nat) : PolyDTMCandidate :=
  { M with timeBound := fun n => c * (n+1)^e
           time_poly := ⟨c,e,fun _ => Nat.le_refl _⟩ }

theorem replaceClock_preserves (M : PolyDTMCandidate) (c e : Nat)
    (hbound : ∀ n, M.timeBound n ≤ c * (n+1)^e)
    (L : BitLanguage) (x : BitString) (h : M.CorrectAt L x) :
    (replaceClock M c e).CorrectAt L x := by
  change M.machine.HaltsWithin (M.timeBound x.length) (initialTMConfig M.machine x) ∧ _ at h
  have hr := run_stable_of_le M.machine (initialTMConfig M.machine x)
    (M.timeBound x.length) (c * (x.length+1)^e) (hbound _) h.1
  change M.machine.HaltsWithin (c * (x.length+1)^e) (initialTMConfig M.machine x) ∧ _
  refine ⟨?_,?_⟩
  · unfold TM.HaltsWithin
    rw [hr]
    exact h.1
  · change M.accepting (M.machine.run (c * (x.length+1)^e) (initialTMConfig M.machine x)).state = true ↔ L x
    rw [hr]
    exact h.2

def LiteralPolynomialFailure (L : BitLanguage) : Prop :=
  ∀ M : PolyDTMCandidate, ∀ c e : Nat, ∃ x : BitString, ¬ (replaceClock M c e).CorrectAt L x

theorem literal_polynomial_failure_iff (L : BitLanguage) :
    LiteralPolynomialFailure L ↔ UniversalFailure L := by
  constructor
  · intro h M
    obtain ⟨c,e,hbound⟩ := M.time_poly
    obtain ⟨x,hx⟩ := h M c e
    exact ⟨x, fun hc => hx (replaceClock_preserves M c e hbound L x hc)⟩
  · intro h M c e
    exact h (replaceClock M c e)

theorem literal_polynomial_closes_original (L : BitLanguage)
    (hNP : InNP L) (h : LiteralPolynomialFailure L) : PneqNP :=
  target_failure_implies_p_ne_np hNP ((literal_polynomial_failure_iff L).mp h)

#print axioms replaceClock_preserves
#print axioms literal_polynomial_failure_iff
#print axioms literal_polynomial_closes_original

#print axioms prefixClock_dominates
#print axioms prefixClock_monotone
#print axioms prefixClock_least
#print axioms prefixClock_poly
#print axioms run_stable_of_halted
#print axioms run_stable_of_le
#print axioms normalized_monotone
#print axioms normalized_preserves_correctAt
#print axioms monotone_failure_iff
#print axioms monotone_failure_implies_not_in_p
#print axioms monotone_failure_closes_original

end MCore.Real.CanonicalFinalProof.ClockRepair
