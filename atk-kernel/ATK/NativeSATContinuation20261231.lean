import ATK.CookLevinReducao
import Mathlib.Data.Fintype.BigOperators

/-! Concrete SAT residuals in the unchanged ATK CNF bit encoding.
Assignments generate unit-clause prefixes; a single unit-clause continuation
queries one coordinate. Distinct assignments must remain distinguishable.
This establishes a state lower bound for one-pass continuation summaries,
not a superpolynomial running-time lower bound for arbitrary machines. -/

namespace ATK.NativeSATContinuation20261231
open ATK.ModeloPNP ATK.CookLevinReducao

def unitClause (i : ℕ) (b : Bool) : Clausula := [(i,b)]

def assignmentCNF {n : ℕ} (a : Fin n → Bool) : CNF :=
  List.ofFn (fun i : Fin n => unitClause i.val (a i))

def assignmentPrefix {n : ℕ} (a : Fin n → Bool) : List Bool :=
  codCNF (assignmentCNF a)

def querySuffix (i : ℕ) (b : Bool) : List Bool :=
  codCNF [unitClause i b]

/-- Prefix length depends only on variable indices, never on assignment signs. -/
theorem assignment_prefix_length {n : ℕ} (a : Fin n → Bool) :
    (assignmentPrefix a).length =
      (List.ofFn fun i : Fin n => 6 + (i.val.bits.flatMap simb).length).sum := by
  simp [assignmentPrefix, assignmentCNF, codCNF, codClausula, codLiteral,
    unitClause, simb, Function.comp_def, Nat.add_comm, Nat.add_left_comm]
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext x
  omega

theorem sat_assignment_constraints {n : ℕ} (a : Fin n → Bool) (τ : ℕ → Bool) :
    Satisfaz τ (assignmentCNF a) ↔ ∀ i : Fin n, τ i.val = a i := by
  constructor
  · intro h i
    have hm : unitClause i.val (a i) ∈ assignmentCNF a := by
      rw [assignmentCNF, List.mem_ofFn]
      exact ⟨i,rfl⟩
    obtain ⟨l,hl,hval⟩ := h _ hm
    simp [unitClause] at hl
    subst l
    exact hval
  · intro h C hC
    rw [assignmentCNF, List.mem_ofFn] at hC
    obtain ⟨i, rfl⟩ := hC
    exact ⟨(i.val,a i), by simp [unitClause], h i⟩

theorem assignment_query_sat_iff {n : ℕ} (a : Fin n → Bool) (i : Fin n) (b : Bool) :
    assignmentPrefix a ++ querySuffix i.val b ∈ SAT ↔ a i = b := by
  have hc : assignmentPrefix a ++ querySuffix i.val b =
      codCNF (assignmentCNF a ++ [unitClause i.val b]) := by
    simp [assignmentPrefix, querySuffix, codCNF]
  rw [hc,codCNF_mem_SAT]
  constructor
  · rintro ⟨τ,h⟩
    have ha : Satisfaz τ (assignmentCNF a) :=
      fun C hC => h C (List.mem_append_left _ hC)
    have hb : τ i.val = b := by
      obtain ⟨l,hl,hval⟩ := h (unitClause i.val b) (by simp)
      simp [unitClause] at hl
      subst l
      exact hval
    exact ((sat_assignment_constraints a τ).mp ha i).symm.trans hb
  · intro hb
    let τ : ℕ → Bool := fun j => if hj : j < n then a ⟨j,hj⟩ else false
    have ha : Satisfaz τ (assignmentCNF a) :=
      (sat_assignment_constraints a τ).mpr (fun j => by simp [τ,j.isLt])
    refine ⟨τ, ?_⟩
    intro C hC
    rcases List.mem_append.mp hC with hC|hC
    · exact ha C hC
    · simp at hC
      subst C
      exact ⟨(i.val,b),by simp [unitClause],by simp [τ,i.isLt,hb]⟩

/-- The concrete native SAT language contains exact equality of n bits
as concatenations of assignment CNFs, including n=0. -/
theorem assignment_pair_sat_iff {n : ℕ} (a b : Fin n → Bool) :
    assignmentPrefix a ++ assignmentPrefix b ∈ SAT ↔ a = b := by
  have hc : assignmentPrefix a ++ assignmentPrefix b =
      codCNF (assignmentCNF a ++ assignmentCNF b) := by
    simp [assignmentPrefix,codCNF]
  rw [hc,codCNF_mem_SAT]
  constructor
  · rintro ⟨τ,h⟩
    have ha : Satisfaz τ (assignmentCNF a) :=
      fun C hC => h C (List.mem_append_left _ hC)
    have hb : Satisfaz τ (assignmentCNF b) :=
      fun C hC => h C (List.mem_append_right _ hC)
    funext i
    exact ((sat_assignment_constraints a τ).mp ha i).symm.trans
      ((sat_assignment_constraints b τ).mp hb i)
  · rintro rfl
    let τ : ℕ → Bool := fun j => if hj : j < n then a ⟨j,hj⟩ else false
    have ha : Satisfaz τ (assignmentCNF a) :=
      (sat_assignment_constraints a τ).mpr (fun j => by simp [τ,j.isLt])
    refine ⟨τ,?_⟩
    intro C hC
    rcases List.mem_append.mp hC with hC|hC <;> exact ha C hC

/-- Any cover of the accepting diagonal by rectangles wholly included in
native SAT needs 2^n rectangles. Rectangles are not assumed disjoint.
This is a concrete communication partition obstruction, not a general
multitape runtime lower bound. -/
theorem native_accepting_rectangle_lower_bound {n : ℕ} {S : Type*} [Fintype S]
    (L R : S → (Fin n → Bool) → Prop)
    (cover : ∀ a, ∃ s, L s a ∧ R s a)
    (sound : ∀ s a b, L s a → R s b →
      assignmentPrefix a ++ assignmentPrefix b ∈ SAT) :
    2^n ≤ Fintype.card S := by
  classical
  choose tag htag using cover
  have hi : Function.Injective tag := by
    intro a b hab
    apply (assignment_pair_sat_iff a b).mp
    apply sound (tag a) a b (htag a).1
    rw [hab]
    exact (htag b).2
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective tag hi

/-- Every two distinct assignment prefixes are distinguished by the same
well-formed unit-clause continuation: no malformed words are needed. -/
theorem native_prefix_distinguishable {n : ℕ} {a b : Fin n → Bool} (h : a ≠ b) :
    ∃ i : Fin n, (assignmentPrefix a ++ querySuffix i.val (a i) ∈ SAT) ∧
      (assignmentPrefix b ++ querySuffix i.val (a i) ∉ SAT) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! hh
    exact h (funext hh)
  exact ⟨i,(assignment_query_sat_iff a i (a i)).mpr rfl,
    fun hs => hi ((assignment_query_sat_iff b i (a i)).mp hs).symm⟩

/-- A summary from which membership after any unit-clause query can be
recovered exactly retains all n independent bits of assignment data. -/
theorem continuation_summary_injective {n : ℕ} {S : Type*}
    (summ : List Bool → S) (answer : S → List Bool → Bool)
    (correct : ∀ a : Fin n → Bool, ∀ i : Fin n, ∀ b : Bool,
      answer (summ (assignmentPrefix a)) (querySuffix i.val b) = true ↔
        assignmentPrefix a ++ querySuffix i.val b ∈ SAT) :
    Function.Injective (fun a : Fin n → Bool => summ (assignmentPrefix a)) := by
  intro a b h
  by_contra hn
  obtain ⟨i,ha,hb⟩ := native_prefix_distinguishable hn
  have ht := (correct a i (a i)).mpr ha
  change summ (assignmentPrefix a) = summ (assignmentPrefix b) at h
  rw [h] at ht
  exact hb ((correct b i (a i)).mp ht)

theorem continuation_state_lower_bound {n : ℕ} {S : Type*} [Fintype S]
    (summ : List Bool → S) (answer : S → List Bool → Bool)
    (correct : ∀ a : Fin n → Bool, ∀ i : Fin n, ∀ b : Bool,
      answer (summ (assignmentPrefix a)) (querySuffix i.val b) = true ↔
        assignmentPrefix a ++ querySuffix i.val b ∈ SAT) :
    2^n ≤ Fintype.card S := by
  have h := Fintype.card_le_of_injective _ (continuation_summary_injective summ answer correct)
  simpa [Fintype.card_fun] using h

theorem no_fixed_finite_continuation_summary {S : Type*} [Fintype S]
    (summ : List Bool → S) (answer : S → List Bool → Bool) :
    ¬ (∀ n : ℕ, ∀ a : Fin n → Bool, ∀ i : Fin n, ∀ b : Bool,
      answer (summ (assignmentPrefix a)) (querySuffix i.val b) = true ↔
        assignmentPrefix a ++ querySuffix i.val b ∈ SAT) := by
  intro h
  have hc := continuation_state_lower_bound summ answer (h (Fintype.card S+1))
  have hl : Fintype.card S+1 ≤ 2^(Fintype.card S+1) := by
    exact Nat.le_of_lt (Nat.lt_two_pow_self)
  omega

/-- Fixed-width binary continuation summaries require at least n bits. -/
theorem fixed_width_memory_lower_bound {n m : ℕ}
    (summ : List Bool → (Fin m → Bool))
    (answer : (Fin m → Bool) → List Bool → Bool)
    (correct : ∀ a : Fin n → Bool, ∀ i : Fin n, ∀ b : Bool,
      answer (summ (assignmentPrefix a)) (querySuffix i.val b) = true ↔
        assignmentPrefix a ++ querySuffix i.val b ∈ SAT) :
    n ≤ m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have h := continuation_state_lower_bound summ answer correct
  simpa [Fintype.card_fun] using h

#print axioms assignment_prefix_length
#print axioms sat_assignment_constraints
#print axioms assignment_query_sat_iff
#print axioms assignment_pair_sat_iff
#print axioms native_accepting_rectangle_lower_bound
#print axioms native_prefix_distinguishable
#print axioms continuation_summary_injective
#print axioms continuation_state_lower_bound
#print axioms no_fixed_finite_continuation_summary
#print axioms fixed_width_memory_lower_bound
end ATK.NativeSATContinuation20261231
