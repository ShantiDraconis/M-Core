import ATK.DualClosure8

namespace ATK.TerminalCompression8
open ATK.DualClosure8

def seed {n : ℕ} (S : Finset (Fin n)) : Finset (Lit n) :=
  S.image fun i => (i,true)

def closure {n : ℕ} (R : Finset (Rule n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i,true) ∈ run R (seed S) n

theorem mem_seed {n : ℕ} {i : Fin n} {S : Finset (Fin n)} :
    (i,true) ∈ seed S ↔ i ∈ S := by simp [seed]

theorem seed_mono {n : ℕ} : Monotone (@seed n) :=
  fun _ _ h => Finset.image_subset_image h

theorem run_seed_mono {n : ℕ} (R : Finset (Rule n)) (k : ℕ) :
    Monotone (fun S => run R (seed S) k) := by
  induction k with
  | zero => exact seed_mono
  | succ k ih => exact fun _ _ h => step_mono R (ih h)

theorem closure_mono {n : ℕ} (R : Finset (Rule n)) : Monotone (closure R) := by
  intro S U h i hi
  simp only [closure, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact run_seed_mono R n h hi

theorem closure_extensive {n : ℕ} (R : Finset (Rule n)) (S : Finset (Fin n)) :
    S ⊆ closure R S := by
  intro i hi
  simp only [closure, Finset.mem_filter, Finset.mem_univ, true_and]
  exact run_mono R (seed S) (Nat.zero_le n) (mem_seed.mpr hi)

theorem closure_univ {n : ℕ} (R : Finset (Rule n)) :
    closure R Finset.univ = Finset.univ :=
  Finset.Subset.antisymm (Finset.subset_univ _) (closure_extensive R _)

def Generators {n : ℕ} (R : Finset (Rule n)) : Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter fun S => closure R S = Finset.univ

theorem mem_generators {n : ℕ} {R : Finset (Rule n)} {S : Finset (Fin n)} :
    S ∈ Generators R ↔ closure R S = Finset.univ := by simp [Generators]

theorem generators_nonempty {n : ℕ} (R : Finset (Rule n)) : (Generators R).Nonempty :=
  ⟨Finset.univ,mem_generators.mpr (closure_univ R)⟩

def mu {n : ℕ} (R : Finset (Rule n)) : ℕ :=
  ((Generators R).image Finset.card).min' ((generators_nonempty R).image _)

theorem mu_le_generator {n : ℕ} {R : Finset (Rule n)} {S : Finset (Fin n)}
    (h : closure R S = Finset.univ) : mu R ≤ S.card := by
  unfold mu
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨S,mem_generators.mpr h,rfl⟩)

theorem mu_witness {n : ℕ} (R : Finset (Rule n)) :
    ∃ S : Finset (Fin n), closure R S = Finset.univ ∧ S.card = mu R := by
  have h : mu R ∈ (Generators R).image Finset.card := Finset.min'_mem _ _
  obtain ⟨S,hS,he⟩ := Finset.mem_image.mp h
  exact ⟨S,mem_generators.mp hS,he⟩

def essential {n : ℕ} (R : Finset (Rule n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ∉ closure R (Finset.univ.erase i)

theorem essential_subset_generator {n : ℕ} {R : Finset (Rule n)} {S : Finset (Fin n)}
    (h : closure R S = Finset.univ) : essential R ⊆ S := by
  intro i hi
  have he : i ∉ closure R (Finset.univ.erase i) := (Finset.mem_filter.mp hi).2
  by_contra hn
  have hsub : S ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj),Finset.mem_univ _⟩
  have hmem : i ∈ closure R S := by rw [h]; exact Finset.mem_univ _
  exact he (closure_mono R hsub hmem)

theorem essential_card_le_mu {n : ℕ} (R : Finset (Rule n)) :
    (essential R).card ≤ mu R := by
  obtain ⟨S,hS,he⟩ := mu_witness R
  rw [← he]
  exact Finset.card_le_card (essential_subset_generator hS)

theorem mu_le_dimension {n : ℕ} (R : Finset (Rule n)) : mu R ≤ n := by
  simpa using mu_le_generator (closure_univ R)

theorem closure_empty_rules {n : ℕ} (S : Finset (Fin n)) :
    closure (∅ : Finset (Rule n)) S = S := by
  have h : ∀ k, run (∅ : Finset (Rule n)) (seed S) k = seed S := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change step ∅ (run ∅ (seed S) k) = seed S
      rw [ih]
      ext l
      simp [mem_step, Ready]
  ext i
  simp [closure,h,mem_seed]

theorem essential_empty_rules {n : ℕ} :
    essential (∅ : Finset (Rule n)) = Finset.univ := by
  ext i
  simp [essential,closure_empty_rules]

theorem mu_empty_rules {n : ℕ} : mu (∅ : Finset (Rule n)) = n := by
  apply le_antisymm (mu_le_dimension _)
  simpa [essential_empty_rules] using essential_card_le_mu (∅ : Finset (Rule n))

/-- Each initial generator is an actual proof term, not an arbitrary seed flag. -/
theorem seed_sound {n : ℕ} {P : Fin n → Prop} {S : Finset (Fin n)}
    (h : ∀ i ∈ S, P i) : Sound P (seed S) := by
  intro l hl
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
  simpa [Holds] using h i hi

/-- Replay the original FINAL_ROOT from a *proved* generating set. -/
theorem generator_original_root {M : ATK.ClosedMath.Models}
    (bridges : ATK.FinalRoot.PontesRestantes M) {R : Finset (Rule 8)} {S : Finset (Fin 8)}
    (hr : RuleSound (Terminal M) R) (hs : ∀ i ∈ S, Terminal M i)
    (hgen : closure R S = Finset.univ) :
    ATK.FinalRoot.Raiz M := by
  apply original_root_replay bridges hr (seed_sound hs) 8
  intro i
  have hi : i ∈ closure R S := by rw [hgen]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp hi).2

/-- The abstract BSD interface alone does not imply O6 ⇒ O7. This
countermodel does NOT refute the actual arithmetic conjecture or any
possible additional theorem about elliptic curves. -/
theorem bsd_rank_not_implies_refined_in_model :
    ∃ M : ATK.Conditional.BSD.BSDModel.{0},
      ATK.Conditional.BSD.RankOpen M ∧ ¬ ATK.Conditional.BSD.RefinedOpen M := by
  refine ⟨⟨Unit, fun _ => 2, fun _ => 2, fun _ => False⟩, ?_, ?_⟩
  · intro E h
    rfl
  · intro h
    exact h ()

theorem bsd_refined_not_implies_rank_in_model :
    ∃ M : ATK.Conditional.BSD.BSDModel.{0},
      ATK.Conditional.BSD.RefinedOpen M ∧ ¬ ATK.Conditional.BSD.RankOpen M := by
  refine ⟨⟨Unit, fun _ => 3, fun _ => 2, fun _ => True⟩, ?_, ?_⟩
  · intro E; trivial
  · intro h
    have he := h () (by decide)
    exact (by decide : (3 : ℕ) ≠ 2) he

/-- A sample with one bidirectional equivalence, not a real conjecture
relation: 256 possible seed subsets, minimal cardinal seven. -/
def exampleRules : Finset (Rule 8) := {({0},1),({1},0)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem example_mu : mu exampleRules = 7 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem example_essential : (essential exampleRules).card = 6 := by decide +kernel


/-- Adding certified rules can only reduce the minimum number of seeds. -/
theorem step_rule_mono {n : ℕ} {R R' : Finset (Rule n)} (h : R ⊆ R')
    (S : Finset (Lit n)) : step R S ⊆ step R' S := by
  intro l hl
  apply mem_step.mpr
  rcases mem_step.mp hl with he | ⟨hp,r,hr,he,hw⟩ | ⟨hn,r,hr,hi,hnr,hw⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl ⟨hp,r,h hr,he,hw⟩)
  · exact Or.inr (Or.inr ⟨hn,r,h hr,hi,hnr,hw⟩)

theorem run_rule_mono {n : ℕ} {R R' : Finset (Rule n)} (h : R ⊆ R')
    (S : Finset (Lit n)) (k : ℕ) : run R S k ⊆ run R' S k := by
  induction k with
  | zero => exact fun _ hi => hi
  | succ k ih =>
    exact (step_rule_mono h _).trans (step_mono R' ih)

theorem mu_antitone_rules {n : ℕ} {R R' : Finset (Rule n)} (h : R ⊆ R') :
    mu R' ≤ mu R := by
  obtain ⟨S,hS,he⟩ := mu_witness R
  rw [← he]
  apply mu_le_generator
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  intro i hi
  have hi' : i ∈ closure R S := by rw [hS]; exact hi
  exact Finset.mem_filter.mpr ⟨hi,run_rule_mono h (seed S) n (Finset.mem_filter.mp hi').2⟩

/-- A single valid nonself edge suffices for a bound n-1, independently of
any conjecture-specific claim. -/
theorem mu_le_of_single_edge {n : ℕ} {R : Finset (Rule n)} {i j : Fin n}
    (hne : i ≠ j) (hr : ({i},j) ∈ R) : mu R ≤ n-1 := by
  let S := (Finset.univ : Finset (Fin n)).erase j
  have hS : closure R S = Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro k hk
    by_cases hkj : k = j
    · subst k
      have hready : Ready R (seed S) (j,true) := by
        refine Or.inl ⟨rfl,({i},j),hr,rfl,?_⟩
        intro a ha
        have hai : a = i := Finset.mem_singleton.mp ha
        subst a
        exact mem_seed.mpr (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩)
      have hstep : (j,true) ∈ run R (seed S) 1 := mem_step.mpr (Or.inr hready)
      have hn : 1 ≤ n := by have := j.isLt; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,run_mono R (seed S) hn hstep⟩
    · exact closure_extensive R S (Finset.mem_erase.mpr ⟨hkj,hk⟩)
  have hc : S.card = n-1 := by
    simp [S,Finset.card_erase_of_mem (Finset.mem_univ j)]
  rw [← hc]
  exact mu_le_generator hS

end ATK.TerminalCompression8

#print axioms ATK.TerminalCompression8.closure_mono
#print axioms ATK.TerminalCompression8.closure_extensive
#print axioms ATK.TerminalCompression8.closure_univ
#print axioms ATK.TerminalCompression8.mu_le_generator
#print axioms ATK.TerminalCompression8.mu_witness
#print axioms ATK.TerminalCompression8.essential_subset_generator
#print axioms ATK.TerminalCompression8.essential_card_le_mu
#print axioms ATK.TerminalCompression8.mu_le_dimension
#print axioms ATK.TerminalCompression8.closure_empty_rules
#print axioms ATK.TerminalCompression8.essential_empty_rules
#print axioms ATK.TerminalCompression8.mu_empty_rules
#print axioms ATK.TerminalCompression8.seed_sound
#print axioms ATK.TerminalCompression8.generator_original_root
#print axioms ATK.TerminalCompression8.bsd_rank_not_implies_refined_in_model
#print axioms ATK.TerminalCompression8.bsd_refined_not_implies_rank_in_model
#print axioms ATK.TerminalCompression8.example_mu
#print axioms ATK.TerminalCompression8.example_essential

#print axioms ATK.TerminalCompression8.step_rule_mono
#print axioms ATK.TerminalCompression8.run_rule_mono
#print axioms ATK.TerminalCompression8.mu_antitone_rules
#print axioms ATK.TerminalCompression8.mu_le_of_single_edge
