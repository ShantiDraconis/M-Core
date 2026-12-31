import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Finite certificate criterion for a minimum generator nucleus
A generator is an element of a fixed admissible finite set. A separating
valuation is a model of the specified Horn rules, not a counterexample to
the mathematical propositions represented by the labels.

The criterion gives an exact minimum whenever a sufficient set is supplied
together with one separating valuation for each member. It counts genuine
rule inputs, including joint-premise rules; no SCC-only lower bound.
-/

namespace ATK.Oraculo.HornMinimality

universe u
variable {α : Type u} [DecidableEq α]

abbrev Rule (α : Type u) := Finset α × α

def Closed (rules : List (Rule α)) (V : α → Prop) : Prop :=
  ∀ r ∈ rules, (∀ a ∈ r.1, V a) → V r.2

def Generates (rules : List (Rule α)) (facts seeds targets : Finset α) : Prop :=
  ∀ V : α → Prop, Closed rules V →
    (∀ a ∈ facts, V a) → (∀ a ∈ seeds, V a) → ∀ t ∈ targets, V t

/-- A closed valuation containing every admissible seed except g, but
failing a target, proves that any admissible generating set must contain g. -/
theorem mandatory_of_separating_valuation
    {rules : List (Rule α)} {facts allowed seeds targets : Finset α} {g : α}
    (hAllowed : seeds ⊆ allowed)
    (hGen : Generates rules facts seeds targets)
    (V : α → Prop) (hClosed : Closed rules V)
    (hFacts : ∀ a ∈ facts, V a)
    (hOthers : ∀ a ∈ allowed, a ≠ g → V a)
    (hMissing : ¬ ∀ t ∈ targets, V t) : g ∈ seeds := by
  by_contra h
  apply hMissing
  apply hGen V hClosed hFacts
  intro a ha
  apply hOthers a (hAllowed ha)
  intro he
  exact h (he ▸ ha)

/-- A sufficient witness W plus independent separating valuations
certifies the minimum cardinality, relative to the exact allowed atoms
and the fixed rules. No bound outside this system is asserted. -/
theorem exact_minimum_of_separating_valuations
    {rules : List (Rule α)} {facts allowed targets W : Finset α}
    (hW : W ⊆ allowed) (hGenW : Generates rules facts W targets)
    (hNec : ∀ g ∈ W, ∃ V : α → Prop,
      Closed rules V ∧ (∀ a ∈ facts, V a) ∧
      (∀ a ∈ allowed, a ≠ g → V a) ∧ ¬ ∀ t ∈ targets, V t) :
    Generates rules facts W targets ∧ W ⊆ allowed ∧
    ∀ S : Finset α, S ⊆ allowed → Generates rules facts S targets → W.card ≤ S.card := by
  refine ⟨hGenW, hW, ?_⟩
  intro S hS hGS
  apply Finset.card_le_card
  intro g hg
  obtain ⟨V, hC, hF, hO, hM⟩ := hNec g hg
  exact mandatory_of_separating_valuation hS hGS V hC hF hO hM

/-- A finite derivation can introduce only a given fact, an admitted seed,
or the conclusion of a rule whose every premise already has a derivation. -/
inductive Derives (rules : List (Rule α)) (facts seeds : Finset α) : α → Prop
  | fact (a : α) (h : a ∈ facts) : Derives rules facts seeds a
  | seed (a : α) (h : a ∈ seeds) : Derives rules facts seeds a
  | step (r : Rule α) (h : r ∈ rules)
      (hp : ∀ a ∈ r.1, Derives rules facts seeds a) : Derives rules facts seeds r.2

theorem derives_sound {rules : List (Rule α)} {facts seeds : Finset α} {a : α}
    (d : Derives rules facts seeds a) (V : α → Prop) (hC : Closed rules V)
    (hF : ∀ a ∈ facts, V a) (hS : ∀ a ∈ seeds, V a) : V a := by
  induction d with
  | fact a ha => exact hF a ha
  | seed a ha => exact hS a ha
  | step r hr _ ih => exact hC r hr ih

theorem generates_of_derivations {rules : List (Rule α)} {facts seeds targets : Finset α}
    (h : ∀ a ∈ targets, Derives rules facts seeds a) :
    Generates rules facts seeds targets := by
  intro V hC hF hS t ht
  exact derives_sound (h t ht) V hC hF hS

#print axioms mandatory_of_separating_valuation
#print axioms exact_minimum_of_separating_valuations
#print axioms derives_sound
#print axioms generates_of_derivations

end ATK.Oraculo.HornMinimality

namespace ATK.Oraculo.HornMinimality
variable {α : Type*} [DecidableEq α]

/-- One separating valuation can also certify that every admissible
generating set meets a whole block of alternative generators. -/
theorem hits_block_of_valuation
    {rules : List (Rule α)} {facts allowed seeds targets block : Finset α}
    (hAllowed : seeds ⊆ allowed) (hGen : Generates rules facts seeds targets)
    (V : α → Prop) (hClosed : Closed rules V)
    (hFacts : ∀ a ∈ facts, V a)
    (hOutside : ∀ a ∈ allowed, a ∉ block → V a)
    (hMissing : ¬ ∀ t ∈ targets, V t) :
    ∃ a ∈ seeds, a ∈ block := by
  by_contra h
  apply hMissing
  apply hGen V hClosed hFacts
  intro a ha
  exact hOutside a (hAllowed ha) (fun hb => h ⟨a, ha, hb⟩)

/-- Pairwise disjoint necessary blocks give a cardinal lower bound. This
handles mutually substitutable generators without counting both. -/
theorem lower_bound_disjoint_blocks
    {ι : Type*} [Fintype ι]
    {rules : List (Rule α)} {facts allowed seeds targets : Finset α}
    (blocks : ι → Finset α) (hDis : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j))
    (hAllowed : seeds ⊆ allowed) (hGen : Generates rules facts seeds targets)
    (hNec : ∀ i, ∃ V : α → Prop, Closed rules V ∧
      (∀ a ∈ facts, V a) ∧
      (∀ a ∈ allowed, a ∉ blocks i → V a) ∧ ¬ ∀ t ∈ targets, V t) :
    Fintype.card ι ≤ seeds.card := by
  classical
  have hit (i : ι) : ∃ a ∈ seeds, a ∈ blocks i := by
    obtain ⟨V, hC, hF, hO, hM⟩ := hNec i
    exact hits_block_of_valuation hAllowed hGen V hC hF hO hM
  let select : ι → ↥seeds := fun i =>
    ⟨Classical.choose (hit i), (Classical.choose_spec (hit i)).1⟩
  have hInj : Function.Injective select := by
    intro i j he
    by_contra hn
    have hi : (select i : α) ∈ blocks i := (Classical.choose_spec (hit i)).2
    have hj : (select i : α) ∈ blocks j := by
      rw [he]
      exact (Classical.choose_spec (hit j)).2
    exact Finset.disjoint_left.mp (hDis i j hn) hi hj
  simpa using Fintype.card_le_of_injective select hInj

def closedBits (rules : List (Rule Nat)) (mask : Nat) : Bool :=
  rules.all (fun r => decide ((∀ n ∈ r.1, mask.testBit n = true) → mask.testBit r.2 = true))

theorem closedBits_sound {rules : List (Rule Nat)} {mask : Nat}
    (h : closedBits rules mask = true) :
    Closed rules (fun n => mask.testBit n = true) := by
  intro r hr hp
  have hR := List.all_eq_true.mp h r hr
  exact (of_decide_eq_true hR) hp

def outsideBits (allowed block : Finset Nat) (mask : Nat) : Bool :=
  decide (∀ n ∈ allowed, n ∉ block → mask.testBit n = true)

theorem outsideBits_sound {allowed block : Finset Nat} {mask : Nat}
    (h : outsideBits allowed block mask = true) :
    ∀ n ∈ allowed, n ∉ block → mask.testBit n = true :=
  of_decide_eq_true h

def replayStep (S : Finset α) (r : Rule α) : Finset α :=
  if r.1 ⊆ S then insert r.2 S else S

/-- Replay is a certificate of sufficient generation, not a guessed
least fixed point. Every step must name an allowed rule. -/
theorem replay_sound (rules trace : List (Rule α)) (S : Finset α)
    (hTrace : ∀ r ∈ trace, r ∈ rules)
    (V : α → Prop) (hC : Closed rules V) (hS : ∀ a ∈ S, V a) :
    ∀ a ∈ trace.foldl replayStep S, V a := by
  induction trace generalizing S with
  | nil => simpa
  | cons r tail ih =>
    apply ih (replayStep S r) (fun x hx => hTrace x (List.mem_cons_of_mem _ hx))
    intro a ha
    unfold replayStep at ha
    split at ha
    · rename_i hp
      rcases Finset.mem_insert.mp ha with he | ha'
      · subst a
        exact hC r (hTrace r List.mem_cons_self) (fun x hx => hS x (hp hx))
      · exact hS a ha'
    · exact hS a ha

theorem generates_of_replay {rules trace : List (Rule α)}
    {facts seeds targets : Finset α}
    (hTrace : ∀ r ∈ trace, r ∈ rules)
    (hTarget : targets ⊆ trace.foldl replayStep (facts ∪ seeds)) :
    Generates rules facts seeds targets := by
  intro V hC hF hS a ha
  exact replay_sound rules trace (facts ∪ seeds) hTrace V hC
    (fun x hx => (Finset.mem_union.mp hx).elim (hF x) (hS x)) a (hTarget ha)

#print axioms hits_block_of_valuation
#print axioms lower_bound_disjoint_blocks
#print axioms closedBits_sound
#print axioms outsideBits_sound
#print axioms replay_sound
#print axioms generates_of_replay
end ATK.Oraculo.HornMinimality
