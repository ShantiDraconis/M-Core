import ATK.FinalRoot

namespace ATK.DualClosure8

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Rule (n : ℕ) := Finset (Fin n) × Fin n

def Holds {n : ℕ} (P : Fin n → Prop) (l : Lit n) : Prop :=
  if l.2 then P l.1 else ¬ P l.1

def Sound {n : ℕ} (P : Fin n → Prop) (S : Finset (Lit n)) : Prop :=
  ∀ l ∈ S, Holds P l

def RuleSound {n : ℕ} (P : Fin n → Prop) (R : Finset (Rule n)) : Prop :=
  ∀ r ∈ R, (∀ j ∈ r.1, P j) → P r.2

def Ready {n : ℕ} (R : Finset (Rule n)) (S : Finset (Lit n)) (l : Lit n) : Prop :=
  (l.2 = true ∧ ∃ r ∈ R, r.2 = l.1 ∧ ∀ j ∈ r.1, (j,true) ∈ S) ∨
  (l.2 = false ∧ ∃ r ∈ R, l.1 ∈ r.1 ∧ (r.2,false) ∈ S ∧
       ∀ j ∈ r.1, j ≠ l.1 → (j,true) ∈ S)

instance readyDecidable {n : ℕ} (R : Finset (Rule n)) (S : Finset (Lit n)) (l : Lit n) : Decidable (Ready R S l) := by
  unfold Ready
  infer_instance

def step {n : ℕ} (R : Finset (Rule n)) (S : Finset (Lit n)) : Finset (Lit n) :=
  S ∪ Finset.univ.filter (Ready R S)

theorem mem_step {n : ℕ} {R : Finset (Rule n)} {S : Finset (Lit n)} {l : Lit n} :
    l ∈ step R S ↔ l ∈ S ∨ Ready R S l := by
  classical
  simp [step]

theorem step_extensive {n : ℕ} (R : Finset (Rule n)) (S : Finset (Lit n)) : S ⊆ step R S :=
  fun _ h => mem_step.mpr (Or.inl h)

theorem ready_sound {n : ℕ} {P : Fin n → Prop} {R : Finset (Rule n)}
    {S : Finset (Lit n)} (hr : RuleSound P R) (hs : Sound P S)
    {l : Lit n} (h : Ready R S l) : Holds P l := by
  rcases h with ⟨hp,r,hrm,he,hw⟩ | ⟨hn,r,hrm,hi,hnr,hw⟩
  · simp only [Holds,hp, ite_true]
    rw [← he]
    apply hr r hrm
    intro j hj
    simpa [Holds] using hs (j,true) (hw j hj)
  · simp only [Holds,hn, Bool.false_eq_true, ite_false]
    intro hpos
    have hn' : ¬ P r.2 := by simpa [Holds] using hs (r.2,false) hnr
    apply hn'
    apply hr r hrm
    intro j hj
    by_cases e : j = l.1
    · exact e ▸ hpos
    · simpa [Holds] using hs (j,true) (hw j hj e)

theorem step_sound {n : ℕ} {P : Fin n → Prop} {R : Finset (Rule n)}
    {S : Finset (Lit n)} (hr : RuleSound P R) (hs : Sound P S) :
    Sound P (step R S) := by
  intro l hl
  rcases mem_step.mp hl with hl | hl
  · exact hs l hl
  · exact ready_sound hr hs hl

theorem step_mono {n : ℕ} (R : Finset (Rule n)) {S U : Finset (Lit n)} (h : S ⊆ U) :
    step R S ⊆ step R U := by
  intro l hl
  apply mem_step.mpr
  rcases mem_step.mp hl with hl | ⟨hp,r,hr,he,hw⟩ | ⟨hn,r,hr,hi,hnr,hw⟩
  · exact Or.inl (h hl)
  · exact Or.inr (Or.inl ⟨hp,r,hr,he,fun j hj => h (hw j hj)⟩)
  · exact Or.inr (Or.inr ⟨hn,r,hr,hi,h hnr,fun j hj he => h (hw j hj he)⟩)

theorem sound_consistent {n : ℕ} {P : Fin n → Prop} {S : Finset (Lit n)}
    (h : Sound P S) (i : Fin n) : ¬ ((i,true) ∈ S ∧ (i,false) ∈ S) := by
  rintro ⟨hp,hn⟩
  have p : P i := by simpa [Holds] using h (i,true) hp
  have np : ¬ P i := by simpa [Holds] using h (i,false) hn
  exact np p

theorem card_sound_le {n : ℕ} {P : Fin n → Prop} {S : Finset (Lit n)}
    (h : Sound P S) : S.card ≤ n := by
  classical
  have hi : Set.InjOn Prod.fst (↑S : Set (Lit n)) := by
    intro a ha b hb e
    rcases a with ⟨i,α⟩
    rcases b with ⟨j,β⟩
    dsimp at e
    subst j
    cases α <;> cases β
    · rfl
    · exact False.elim (sound_consistent h i ⟨hb,ha⟩)
    · exact False.elim (sound_consistent h i ⟨ha,hb⟩)
    · rfl
  have hc : (S.image Prod.fst).card = S.card := Finset.card_image_of_injOn hi
  rw [← hc]
  simpa using Finset.card_le_univ (S.image Prod.fst)

def run {n : ℕ} (R : Finset (Rule n)) (S : Finset (Lit n)) : ℕ → Finset (Lit n)
  | 0 => S
  | k+1 => step R (run R S k)

theorem run_sound {n : ℕ} {P : Fin n → Prop} {R : Finset (Rule n)}
    {S : Finset (Lit n)} (hr : RuleSound P R) (hs : Sound P S) (k : ℕ) :
    Sound P (run R S k) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact step_sound hr ih

theorem run_succ_subset {n : ℕ} (R : Finset (Rule n)) (S : Finset (Lit n)) (k : ℕ) :
    run R S k ⊆ run R S (k+1) := step_extensive R (run R S k)

theorem run_mono {n : ℕ} (R : Finset (Rule n)) (S : Finset (Lit n)) :
    Monotone (run R S) := monotone_nat_of_le_succ (run_succ_subset R S)

theorem card_run_lower {n : ℕ} (R : Finset (Rule n)) (S : Finset (Lit n)) (k : ℕ)
    (h : ∀ j < k, run R S (j+1) ≠ run R S j) : k ≤ (run R S k).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hl := ih (fun j hj => h j (by omega))
    have hc : (run R S k).card < (run R S (k+1)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨run_succ_subset R S k, Ne.symm (h k (by omega))⟩)
    omega

/-- At most n strict additions for a consistent finite literal state. -/
theorem stabilize {n : ℕ} {P : Fin n → Prop} {R : Finset (Rule n)}
    {S : Finset (Lit n)} (hr : RuleSound P R) (hs : Sound P S) :
    ∃ k ≤ n, run R S (k+1) = run R S k := by
  by_contra h
  push Not at h
  have hl := card_run_lower R S (n+1) (fun j hj => h j (by omega))
  have hu := card_sound_le (run_sound hr hs (n+1))
  omega

theorem run_le_closed {n : ℕ} (R : Finset (Rule n)) {S U : Finset (Lit n)}
    (hi : S ⊆ U) (hc : step R U = U) (k : ℕ) : run R S k ⊆ U := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    change step R (run R S k) ⊆ U
    rw [← hc]
    exact step_mono R ih

theorem least_fixed {n : ℕ} (R : Finset (Rule n)) (S : Finset (Lit n)) {k : ℕ}
    (h : run R S (k+1) = run R S k) :
    step R (run R S k) = run R S k ∧ S ⊆ run R S k ∧
      ∀ U, S ⊆ U → step R U = U → run R S k ⊆ U :=
  ⟨h, run_mono R S (Nat.zero_le k), fun _ hi hc => run_le_closed R hi hc k⟩

theorem new_ready {n : ℕ} {R : Finset (Rule n)} {S : Finset (Lit n)} {l : Lit n}
    {k : ℕ} (hnew : l ∈ run R S (k+1)) (hold : l ∉ run R S k) :
    Ready R (run R S k) l := (mem_step.mp hnew).resolve_left hold

noncomputable def birth {n : ℕ} (R : Finset (Rule n)) (S : Finset (Lit n)) (l : Lit n)
    (h : ∃ k, l ∈ run R S k) : ℕ := Nat.find h

/-- Any premise in the earlier state has a strictly earlier first occurrence
than a genuinely new literal. This applies to each positive and negative inference. -/
theorem birth_strict {n : ℕ} {R : Finset (Rule n)} {S : Finset (Lit n)} {a b : Lit n}
    {k : ℕ} (ha : a ∈ run R S k) (hb : b ∈ run R S (k+1)) (hnew : b ∉ run R S k) :
    birth R S a ⟨k,ha⟩ < birth R S b ⟨k+1,hb⟩ := by
  have h1 : birth R S a ⟨k,ha⟩ ≤ k := Nat.find_min' _ ha
  have h2 : k < birth R S b ⟨k+1,hb⟩ := by
    by_contra! hh
    have hmem : b ∈ run R S (birth R S b ⟨k+1,hb⟩) := by
      unfold birth
      exact Nat.find_spec (show ∃ j, b ∈ run R S j from ⟨k+1,hb⟩)
    exact hnew (run_mono R S hh hmem)
  omega

theorem no_cycle (τ : ℕ → ℕ) (m : ℕ) (h : ∀ j < m, τ j < τ (j+1)) (hm : 0 < m) :
    τ m ≠ τ 0 := by
  have hle : ∀ k ≤ m, τ 0 ≤ τ k := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (h k (by omega)).le
  have hlt : τ 0 < τ m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact lt_of_le_of_lt (hle k (by omega)) (h k (by omega))
  exact hlt.ne'

/-- Exact eight producer types from the historical FINAL_ROOT. The eighth is
the second BSD obligation, not Poincaré or an artificial time proposition. -/
def Terminal (M : ATK.ClosedMath.Models) (i : Fin 8) : Prop :=
  match i.val with
  | 0 => IsEmpty ATK.ForaDaLinha.ZeroFora
  | 1 => ATK.BealCompleto.ExclusaoResidualFinal
  | 2 => ATK.Conditional.NavierStokes.EnstrophyAPrioriBound M.ns
  | 3 => ATK.Conditional.PvsNP.SATNotInP M.cx M.sat
  | 4 => ATK.Conditional.Hodge.MiddleCodimension M.hodge
  | 5 => ATK.Conditional.BSD.RankOpen M.bsd
  | 6 => ATK.Conditional.BSD.RefinedOpen M.bsd
  | _ => ATK.Conditional.YangMills.ConstructiveYM4D M.ym

theorem terminals_to_original {M : ATK.ClosedMath.Models} (h : ∀ i, Terminal M i) :
    ATK.FinalRoot.Produtores M :=
  ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7⟩

theorem original_root_replay {M : ATK.ClosedMath.Models}
    (bridges : ATK.FinalRoot.PontesRestantes M) {R : Finset (Rule 8)}
    {S : Finset (Lit 8)} (hr : RuleSound (Terminal M) R) (hs : Sound (Terminal M) S)
    (k : ℕ) (hfull : ∀ i : Fin 8, (i,true) ∈ run R S k) :
    ATK.FinalRoot.Raiz M :=
  ATK.FinalRoot.raiz_de_produtores bridges (terminals_to_original
    (fun i => by simpa [Holds] using run_sound hr hs k (i,true) (hfull i)))

theorem stabilized_with_open_axes : step (∅ : Finset (Rule 8)) (∅ : Finset (Lit 8)) = ∅ ∧
    ¬ (∀ i : Fin 8, (i,true) ∈ (∅ : Finset (Lit 8))) := by
  constructor
  · ext l
    simp [mem_step, Ready]
  · intro h
    simpa using h 0


/-- Sharpness witness: eight independently sound rules, each waiting for
the previous positive literal. Here the eight propositions are True,
not the conjectures. The first rule has no premises. -/
def chainRules : Finset (Rule 8) :=
  {(∅,0), ({0},1), ({1},2), ({2},3), ({3},4), ({4},5), ({5},6), ({6},7)}

theorem chainRules_sound : RuleSound (fun _ : Fin 8 => True) chainRules := by
  intro r hr h
  trivial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chain_sharp : (∀ k : Fin 8, run chainRules ∅ (k.val+1) ≠ run chainRules ∅ k.val) ∧
    run chainRules ∅ 9 = run chainRules ∅ 8 ∧
    (∀ i : Fin 8, (i,true) ∈ run chainRules ∅ 8) := by
  decide +kernel


/-- Concrete reverse links from the original seven statements. RH, Beal,
Hodge and the two BSD obligations reverse outright; P≠NP reverses under
its genuine Cook–Levin bridge. NS and YM are not asserted in reverse. -/
theorem original_root_reverse_six {M : ATK.ClosedMath.Models}
    (bridges : ATK.FinalRoot.PontesRestantes M) (h : ATK.FinalRoot.Raiz M) :
    Terminal M 0 ∧ Terminal M 1 ∧ Terminal M 3 ∧ Terminal M 4 ∧
      Terminal M 5 ∧ Terminal M 6 := by
  obtain ⟨hRH,hB,hNS,hP,hH,hBSD,hYM⟩ := h
  have hb := ATK.FinalRoot.produtores_fieis_de_raiz
    (M := M) ⟨hRH,hB,hNS,hP,hH,hBSD,hYM⟩
  refine ⟨hb.1,hb.2,(ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P bridges.cookLevin).mp hP,
    ?_,?_,hBSD.2⟩
  · intro X hX p α hp1 hp2 hα
    exact hH X hX p α hα
  · intro E he
    exact (hBSD.1 E).symm

theorem root_and_two_residuals_iff {M : ATK.ClosedMath.Models}
    (bridges : ATK.FinalRoot.PontesRestantes M) :
    (ATK.FinalRoot.Raiz M ∧ Terminal M 2 ∧ Terminal M 7) ↔ (∀ i, Terminal M i) := by
  constructor
  · rintro ⟨h,hn,hy⟩ i
    obtain ⟨h0,h1,h3,h4,h5,h6⟩ := original_root_reverse_six bridges h
    fin_cases i
    · exact h0
    · exact h1
    · exact hn
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact hy
  · intro h
    exact ⟨ATK.FinalRoot.raiz_de_produtores bridges (terminals_to_original h), h 2, h 7⟩

/-- A certified negative literal cannot be promoted to the positive field. -/
theorem terminal_refutation {M : ATK.ClosedMath.Models} {R : Finset (Rule 8)}
    {S : Finset (Lit 8)} (hr : RuleSound (Terminal M) R) (hs : Sound (Terminal M) S)
    (k : ℕ) (i : Fin 8) (hneg : (i,false) ∈ run R S k) :
    ¬ Terminal M i := by
  simpa [Holds] using run_sound hr hs k (i,false) hneg

end ATK.DualClosure8

#print axioms ATK.DualClosure8.ready_sound
#print axioms ATK.DualClosure8.step_sound
#print axioms ATK.DualClosure8.step_mono
#print axioms ATK.DualClosure8.sound_consistent
#print axioms ATK.DualClosure8.card_sound_le
#print axioms ATK.DualClosure8.run_sound
#print axioms ATK.DualClosure8.run_mono
#print axioms ATK.DualClosure8.card_run_lower
#print axioms ATK.DualClosure8.stabilize
#print axioms ATK.DualClosure8.least_fixed
#print axioms ATK.DualClosure8.new_ready
#print axioms ATK.DualClosure8.birth_strict
#print axioms ATK.DualClosure8.no_cycle
#print axioms ATK.DualClosure8.terminals_to_original
#print axioms ATK.DualClosure8.original_root_replay
#print axioms ATK.DualClosure8.stabilized_with_open_axes

#print axioms ATK.DualClosure8.chainRules_sound
#print axioms ATK.DualClosure8.chain_sharp

#print axioms ATK.DualClosure8.original_root_reverse_six
#print axioms ATK.DualClosure8.root_and_two_residuals_iff
#print axioms ATK.DualClosure8.terminal_refutation
