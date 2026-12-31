import ATK.RuntimeTolerance
import ATK.ComposicaoTM2
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic

namespace MCore.Accumulated
open MCore.Frontier Set Turing Computability StateTransition ATK.LigacaoPNP
open scoped BigOperators

noncomputable def drop (r : ℕ → ℝ) (n : ℕ) : ℝ := (r n-r (n+1))/r n
noncomputable def budget (r : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, drop r i

theorem drop_nonneg {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) (hm : Antitone r) (n : ℕ) :
    0 ≤ drop r n := div_nonneg (sub_nonneg.mpr (hm (Nat.le_succ n))) (hp n).le

theorem budget_succ (r : ℕ → ℝ) (n : ℕ) :
    budget r (n+1) = budget r n + drop r n := by
  simp [budget,Finset.sum_range_succ]

theorem drop_identity {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) (n : ℕ) :
    r n * drop r n = r n-r (n+1) := by
  unfold drop
  field_simp [(hp n).ne']

/-- Exact tail inequality. No logarithms, limiting products, or choice of tolerances. -/
theorem block_loss {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) (hm : Antitone r) (m n : ℕ) :
    r m-r (m+n) ≤ r m*(budget r (m+n)-budget r m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := drop_identity hp (m+n)
    have hle := mul_le_mul_of_nonneg_right (hm (Nat.le_add_right m n)) (drop_nonneg hp hm (m+n))
    rw [show m+(n+1)=m+n+1 by omega,budget_succ]
    linarith [mul_add (r m) (budget r (m+n)-budget r m) (drop r (m+n))]

theorem budget_bound {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) (hm : Antitone r)
    {e : ℝ} (he : 0 < e) (hr : ∀ n, e ≤ r n) (n : ℕ) :
    e * budget r n ≤ r 0-r n := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    have h := drop_identity hp n
    have hle := mul_le_mul_of_nonneg_right (hr n) (drop_nonneg hp hm n)
    rw [budget_succ,mul_add]
    linarith

/-- A bounded accumulated fractional loss is equivalent to a uniform positive
    lower bound. Quantitative proof: select m with remaining budget < 1/2. -/
theorem bounded_budget_iff {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) (hm : Antitone r) :
    BddAbove (range (budget r)) ↔ ∃ e : ℝ, 0 < e ∧ ∀ n, e ≤ r n := by
  constructor
  · intro hb
    obtain ⟨v,⟨m,rfl⟩,hm'⟩ :=
      exists_lt_of_lt_csSup (range_nonempty (budget r))
        (show sSup (range (budget r))-(1/2:ℝ) < sSup (range (budget r)) by linarith)
    refine ⟨r m/2,div_pos (hp m) (by norm_num),fun n => ?_⟩
    by_cases hmn : m ≤ n
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hS := le_csSup hb (mem_range_self (m+j))
      have hB := block_loss hp hm m j
      have ht : budget r (m+j)-budget r m ≤ 1/2 := by linarith
      have ht' := mul_le_mul_of_nonneg_left ht (hp m).le
      linarith
    · have h := hm (le_of_not_ge hmn)
      linarith [hp m]
  · rintro ⟨e,he,hr⟩
    refine ⟨r 0/e,?_⟩
    rintro _ ⟨n,rfl⟩
    apply (le_div_iff₀ he).2
    have h := budget_bound hp hm he hr n
    linarith [hp n]

noncomputable def envelope (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => v 0
  | n+1 => min (envelope v n) (v (n+1))

theorem envelope_pos {v : ℕ → ℝ} (hp : ∀ n, 0 < v n) (n : ℕ) : 0 < envelope v n := by
  induction n with
  | zero => exact hp 0
  | succ n ih => exact lt_min ih (hp _)

theorem envelope_antitone (v : ℕ → ℝ) : Antitone (envelope v) :=
  antitone_nat_of_succ_le fun n => min_le_left _ _

theorem envelope_le (v : ℕ → ℝ) (n : ℕ) : envelope v n ≤ v n := by
  cases n with
  | zero => rfl
  | succ n => exact min_le_right _ _

theorem envelope_lower_iff (v : ℕ → ℝ) (e : ℝ) :
    (∀ n, e ≤ envelope v n) ↔ ∀ n, e ≤ v n := by
  constructor
  · intro h n
    exact (h n).trans (envelope_le v n)
  · intro h n
    induction n with
    | zero => exact h 0
    | succ n ih => exact le_min ih (h _)

def wordAt (n : ℕ) : Palavra := (Encodable.decode n).getD []
theorem wordAt_surjective : Function.Surjective wordAt :=
  Encodable.surjective_decode_getD Palavra []

noncomputable def trace {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) : ℝ :=
  machineTolerance A (wordAt n)

theorem trace_pos {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    0 < trace A n := by
  change 0 < ((machineTolerance A (wordAt n):ℚ):ℝ)
  exact_mod_cast tolerance_pos (wordAt n).length (runtime A (wordAt n))

/-- Bounded cumulative relative loss in an exhaustive enumeration of raw words
    characterizes the original EmPQ, independently of finite tests. -/
theorem native_EmP_iff_bounded_loss (L : Linguagem) :
    EmPQ L ↔ ∃ χ : Palavra → Bool, (∀ w, w∈L ↔ χ w=true) ∧
      ∃ A : TM2Computable cod encodeBool χ, BddAbove (range (budget (envelope (trace A)))) := by
  rw [native_EmP_iff_tolerance]
  refine exists_congr fun χ => and_congr_right fun _ => exists_congr fun A => ?_
  rw [bounded_budget_iff (envelope_pos (trace_pos A)) (envelope_antitone _)]
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨1/((K:ℝ)+1),by positivity,(envelope_lower_iff _ _).2 ?_⟩
    intro n
    have h := hK (wordAt n)
    change 1/((K:ℝ)+1) ≤ ((machineTolerance A (wordAt n):ℚ):ℝ)
    have hR := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hR
    exact hR
  · rintro ⟨e,he,heA⟩
    obtain ⟨K,hK⟩ := exists_nat_gt (1/e)
    have hK' : 1/((K:ℝ)+1) ≤ e := by
      apply (div_le_iff₀ (by positivity : 0 < (K:ℝ)+1)).2
      have h := (div_lt_iff₀ he).mp hK
      nlinarith
    refine ⟨K,fun w => ?_⟩
    obtain ⟨n,rfl⟩ := wordAt_surjective w
    have h := hK'.trans ((envelope_lower_iff _ _).mp heA n)
    change 1/((K:ℝ)+1) ≤ ((machineTolerance A (wordAt n):ℚ):ℝ) at h
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact h

theorem native_not_EmP_iff_unbounded_loss (L : Linguagem) :
    ¬ EmPQ L ↔ ∀ χ : Palavra → Bool, (∀ w, w∈L ↔ χ w=true) →
      ∀ A : TM2Computable cod encodeBool χ, ¬ BddAbove (range (budget (envelope (trace A)))) := by
  rw [native_EmP_iff_bounded_loss]
  push Not
  rfl

theorem summable_drop_iff {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) (hm : Antitone r) :
    Summable (drop r) ↔ ∃ e : ℝ, 0 < e ∧ ∀ n, e ≤ r n := by
  rw [← bounded_budget_iff hp hm]
  constructor
  · intro hs
    refine ⟨∑' n, drop r n,?_⟩
    rintro _ ⟨n,rfl⟩
    exact hs.sum_le_tsum _ (fun i _ => drop_nonneg hp hm i)
  · rintro ⟨b,hb⟩
    exact summable_of_sum_range_le (drop_nonneg hp hm) fun n => hb (mem_range_self n)

/-- Only a monotone positive transformation with a vanishing right limit is
    required; continuity away from zero is unnecessary. -/
theorem tolerance_transform_iff (v : ℕ → ℝ) (hp : ∀ n, 0 < v n) (f : ℝ → ℝ)
    (hm : Monotone f) (hf : ∀ x, 0 < x → 0 < f x)
    (hzero : ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ f d < e) :
    (∃ e : ℝ, 0 < e ∧ ∀ n, e ≤ f (v n)) ↔
    (∃ e : ℝ, 0 < e ∧ ∀ n, e ≤ v n) := by
  constructor
  · rintro ⟨e,he,hev⟩
    obtain ⟨d,hd,hfd⟩ := hzero e he
    refine ⟨d,hd,fun n => ?_⟩
    by_contra! hn
    exact (not_lt_of_ge (hev n)) ((hm hn.le).trans_lt hfd)
  · rintro ⟨e,he,hev⟩
    exact ⟨f e,hf e he,fun n => hm (hev n)⟩

theorem continuous_transform_iff (v : ℕ → ℝ) (hp : ∀ n, 0 < v n) (f : ℝ → ℝ)
    (hm : StrictMono f) (h0 : f 0 = 0) (hc : ContinuousAt f 0) :
    (∃ e : ℝ, 0 < e ∧ ∀ n, e ≤ f (v n)) ↔
    (∃ e : ℝ, 0 < e ∧ ∀ n, e ≤ v n) := by
  apply tolerance_transform_iff v hp f hm.monotone
  · intro x hx
    simpa [h0] using hm hx
  · intro e he
    obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp hc e he
    refine ⟨d/2,by linarith,?_⟩
    have hh : dist (d/2) 0 < d := by
      rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
      linarith
    have hh' := h hh
    rw [Real.dist_eq,h0,sub_zero] at hh'
    exact (le_abs_self _).trans_lt hh'

theorem native_EmP_iff_summable_compression (L : Linguagem) :
    EmPQ L ↔ ∃ χ : Palavra → Bool, (∀ w, w∈L ↔ χ w=true) ∧
      ∃ A : TM2Computable cod encodeBool χ, Summable (drop (envelope (trace A))) := by
  rw [native_EmP_iff_bounded_loss]
  refine exists_congr fun χ => and_congr_right fun _ => exists_congr fun A => ?_
  rw [summable_drop_iff (envelope_pos (trace_pos A)) (envelope_antitone _),
    bounded_budget_iff (envelope_pos (trace_pos A)) (envelope_antitone _)]

theorem native_not_EmP_iff_divergent_compression (L : Linguagem) :
    ¬ EmPQ L ↔ ∀ χ : Palavra → Bool, (∀ w, w∈L ↔ χ w=true) →
      ∀ A : TM2Computable cod encodeBool χ,
        Filter.Tendsto (budget (envelope (trace A))) Filter.atTop Filter.atTop := by
  rw [native_not_EmP_iff_unbounded_loss]
  refine forall_congr' fun χ => imp_congr_right fun _ => forall_congr' fun A => ?_
  have hp := envelope_pos (trace_pos A)
  have hm := envelope_antitone (trace A)
  rw [bounded_budget_iff hp hm,← summable_drop_iff hp hm]
  have h := summable_iff_not_tendsto_nat_atTop_of_nonneg (drop_nonneg hp hm)
  change Summable (drop (envelope (trace A))) ↔ ¬ Filter.Tendsto (budget (envelope (trace A))) Filter.atTop Filter.atTop at h
  tauto

/-- Abstract finite-prefix obstruction: every positive decreasing finite trace
    admits a bounded-loss extension and an unbounded-loss extension.
    This concerns sequences, not the realizability by a particular machine. -/
theorem finite_prefix_obstruction (r : ℕ → ℝ) (hp : ∀ n, 0 < r n)
    (hm : Antitone r) (m : ℕ) :
    ∃ a b : ℕ → ℝ,
      (∀ n ≤ m, a n = r n ∧ b n = r n) ∧
      (∀ n, 0 < a n ∧ 0 < b n) ∧ Antitone a ∧ Antitone b ∧
      BddAbove (range (budget a)) ∧ ¬ BddAbove (range (budget b)) := by
  let a : ℕ → ℝ := fun n => r (min n m)
  let b : ℕ → ℝ := fun n => if n ≤ m then r n else r m/((n-m:ℕ)+1:ℝ)
  have ha : ∀ n, 0 < a n := fun n => hp _
  have hb : ∀ n, 0 < b n := by
    intro n
    dsimp [b]
    split_ifs
    · exact hp n
    · exact div_pos (hp m) (by positivity)
  have hma : Antitone a := fun i j hij => hm (min_le_min_right _ hij)
  have hmb : Antitone b := by
    intro i j hij
    by_cases hi : i ≤ m
    · by_cases hj : j ≤ m
      · simpa [b,hi,hj] using hm hij
      · have hden : 1 ≤ (↑(j-m):ℝ)+1 := by
          have : 0 ≤ (↑(j-m):ℝ) := by positivity
          linarith
        simpa [b,hi,hj] using (div_le_self (hp m).le hden).trans (hm hi)
    · have hj : ¬ j ≤ m := by omega
      have hle : (↑(i-m):ℝ)+1 ≤ (↑(j-m):ℝ)+1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.sub_le_sub_right hij m) 1
      simpa [b,hi,hj] using div_le_div_of_nonneg_left (hp m).le (by positivity) hle
  refine ⟨a,b,fun n hn => ?_,fun n => ⟨ha n,hb n⟩,hma,hmb,?_,?_⟩
  · simp [a,b,min_eq_left hn,hn]
  · exact (bounded_budget_iff ha hma).2 ⟨r m,hp m,fun n => hm (min_le_right _ _)⟩
  · rw [bounded_budget_iff hb hmb]
    rintro ⟨e,he,hbe⟩
    obtain ⟨k,hk⟩ := exists_nat_gt (r m/e)
    have h := hbe (m+k+1)
    have hn : ¬ m+k+1 ≤ m := by omega
    simp only [b,if_neg hn] at h
    have hm' : m+k+1-m=k+1 := by omega
    rw [hm'] at h
    have h' := (le_div_iff₀ (by positivity : 0 < (↑(k+1):ℝ)+1)).1 h
    have hk' := (div_lt_iff₀ he).1 hk
    push_cast at h'
    nlinarith

end MCore.Accumulated
#print axioms MCore.Accumulated.block_loss
#print axioms MCore.Accumulated.budget_bound
#print axioms MCore.Accumulated.bounded_budget_iff
#print axioms MCore.Accumulated.envelope_pos
#print axioms MCore.Accumulated.envelope_antitone
#print axioms MCore.Accumulated.envelope_lower_iff
#print axioms MCore.Accumulated.wordAt_surjective
#print axioms MCore.Accumulated.native_EmP_iff_bounded_loss
#print axioms MCore.Accumulated.native_not_EmP_iff_unbounded_loss

#print axioms MCore.Accumulated.summable_drop_iff
#print axioms MCore.Accumulated.tolerance_transform_iff
#print axioms MCore.Accumulated.continuous_transform_iff
#print axioms MCore.Accumulated.native_EmP_iff_summable_compression
#print axioms MCore.Accumulated.native_not_EmP_iff_divergent_compression

#print axioms MCore.Accumulated.finite_prefix_obstruction
#print axioms MCore.Accumulated.drop_identity
#print axioms MCore.Accumulated.drop_nonneg
#print axioms MCore.Accumulated.budget_succ
#print axioms MCore.Accumulated.envelope_le
#print axioms MCore.Accumulated.trace_pos

namespace MCore.Accumulated
open ATK.LigacaoPNP MCore.Frontier ATK.ComposicaoTM2
open Turing Computability StateTransition Function
open Turing.TM2.Stmt
set_option maxHeartbeats 4000000

section StackFlow
variable {K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*} {Λ σ : Type*}

/-- Static maximum of pop instructions along one control-flow path. -/
def pops : Turing.TM2.Stmt Γ Λ σ → ℕ
  | push _ _ q => pops q
  | peek _ _ q => pops q
  | pop _ _ q => pops q + 1
  | load _ q => pops q
  | branch _ q₁ q₂ => max (pops q₁) (pops q₂)
  | goto _ => 0
  | halt => 0

/-- Exact physical stack flow: number of insertions and successful removals
on the actual branch, retaining both directions instead of a truncated net. -/
def actualFlow : Turing.TM2.Stmt Γ Λ σ → σ → (∀ k, List (Γ k)) → ℕ × ℕ
  | push k f q,v,S =>
      let p := actualFlow q v (update S k (f v :: S k))
      (p.1+1,p.2)
  | peek k f q,v,S => actualFlow q (f v (S k).head?) S
  | pop k f q,v,S =>
      let p := actualFlow q (f v (S k).head?) (update S k (S k).tail)
      (p.1,p.2+min 1 (S k).length)
  | load a q,v,S => actualFlow q (a v) S
  | branch f q₁ q₂,v,S => if f v then actualFlow q₁ v S else actualFlow q₂ v S
  | goto _,_,_ => (0,0)
  | halt,_,_ => (0,0)

omit [Fintype K] in
theorem actualFlow_bounds (q : Turing.TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
      (actualFlow q v S).1 ≤ pushes q ∧ (actualFlow q v S).2 ≤ pops q := by
  induction q with
  | push k f q ih =>
    intro v S
    have hh := ih v (update S k (f v :: S k))
    simp only [actualFlow,pushes,pops]
    omega
  | peek k f q ih => intro v S; exact ih _ _
  | pop k f q ih =>
    intro v S
    have hh := ih (f v (S k).head?) (update S k (S k).tail)
    simp only [actualFlow,pushes,pops]
    omega
  | load a q ih => intro v S; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [actualFlow,pushes,pops]
    cases h : f v
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨(ih₂ v S).1.trans (le_max_right _ _),(ih₂ v S).2.trans (le_max_right _ _)⟩
    · simp only [ite_true]
      exact ⟨(ih₁ v S).1.trans (le_max_left _ _),(ih₁ v S).2.trans (le_max_left _ _)⟩
  | goto l => intro v S; simp [actualFlow,pushes,pops]
  | halt => intro v S; simp [actualFlow,pushes,pops]

/-- Stack-symbol conservation on the actual command, including an empty pop
(which consumes exactly no symbol) and arbitrary branch labels. -/
theorem actualFlow_conservation (q : Turing.TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
      tam S + (actualFlow q v S).1 =
        tam (Turing.TM2.stepAux q v S).stk + (actualFlow q v S).2 := by
  induction q with
  | push k f q ih =>
    intro v S
    have h1 := ih v (update S k (f v :: S k))
    have h2 := tam_update S k (f v :: S k)
    simp only [List.length_cons] at h2
    simp only [actualFlow,Turing.TM2.stepAux]
    omega
  | peek k f q ih => intro v S; exact ih _ _
  | pop k f q ih =>
    intro v S
    have h1 := ih (f v (S k).head?) (update S k (S k).tail)
    have h2 := tam_update S k (S k).tail
    have h3 : (S k).tail.length + min 1 (S k).length = (S k).length := by
      cases S k <;> simp
    simp only [actualFlow,Turing.TM2.stepAux]
    omega
  | load a q ih => intro v S; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [actualFlow,Turing.TM2.stepAux]
    cases h : f v
    · simpa using ih₂ v S
    · simpa using ih₁ v S
  | goto l => intro v S; simp [actualFlow,Turing.TM2.stepAux]
  | halt => intro v S; simp [actualFlow,Turing.TM2.stepAux]

theorem tam_stepAux_loss (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    tam S ≤ tam (Turing.TM2.stepAux q v S).stk + pops q := by
  have h := actualFlow_conservation q v S
  have hb := (actualFlow_bounds q v S).2
  omega

variable [Fintype Λ]
/-- Genuine programme-wide finite removal capacity. -/
def popMax (m : Λ → Turing.TM2.Stmt Γ Λ σ) : ℕ :=
  Finset.univ.sup fun l => pops (m l)

theorem tam_step_loss (m : Λ → Turing.TM2.Stmt Γ Λ σ) (c c' : Turing.TM2.Cfg Γ Λ σ)
    (h : Turing.TM2.step m c = some c') :
    tam c.stk ≤ tam c'.stk + popMax m := by
  rcases c with ⟨_ | l,v,S⟩
  · simp [Turing.TM2.step] at h
  · simp only [Turing.TM2.step,Option.some.injEq] at h
    subst h
    exact (tam_stepAux_loss (m l) v S).trans
      (Nat.add_le_add_left (Finset.le_sup (f:=fun l => pops (m l)) (Finset.mem_univ l)) _)

theorem tam_iterate_loss (m : Λ → Turing.TM2.Stmt Γ Λ σ) :
    ∀ (n : ℕ) (a b : Turing.TM2.Cfg Γ Λ σ),
      (flip bind (Turing.TM2.step m))^[n] (some a) = some b →
        tam a.stk ≤ tam b.stk + n*popMax m := by
  intro n
  induction n with
  | zero => intro a b h; simp only [iterate_zero,id,Option.some.injEq] at h; subst h; simp
  | succ n ih =>
    intro a b h
    rw [iterate_succ_apply] at h
    have hb : flip bind (Turing.TM2.step m) (some a) = Turing.TM2.step m a := rfl
    rw [hb] at h
    cases ha : Turing.TM2.step m a with
    | none => rw [ha,iterate_none] at h; exact absurd h (by simp)
    | some a' =>
      rw [ha] at h
      have h1 := tam_step_loss m a a' ha
      have h2 := ih a' b h
      calc tam a.stk ≤ tam a'.stk+popMax m := h1
        _ ≤ tam b.stk+n*popMax m+popMax m := by omega
        _ = tam b.stk+(n+1)*popMax m := by ring

end StackFlow

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

theorem entrada_le (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (s' : List (tm.Γ tm.k₁)) (n : ℕ)
    (h : (flip bind (Turing.TM2.step tm.m))^[n] (some (initList tm s)) = some (haltList tm s')) :
    s.length ≤ s'.length + n*popMax tm.m := by
  have hh := tam_iterate_loss tm.m n _ _ h
  rwa [tam_initList,tam_haltList] at hh

/-- The genuine Boolean decider must discharge its input stack: the input
length and its final single output bit are not abstract proxy measures. -/
theorem runtime_linear_floor {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (w : Palavra) :
    w.length ≤ 1+runtime A w*popMax A.tm.m := by
  have h := (A.outputsFun w).evals_in_steps
  change (flip bind (Turing.TM2.step A.tm.m))^[runtime A w]
    (some (initList A.tm (List.map A.inputAlphabet.invFun (cod w)))) =
    some (haltList A.tm (List.map A.outputAlphabet.invFun (encodeBool (χ w)))) at h
  have hh := entrada_le A.tm _ _ _ h
  simpa [cod,encodeBool] using hh

theorem popMax_pos {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) :
    0 < popMax A.tm.m := by
  have h := runtime_linear_floor A [false,false]
  by_contra! hn
  have hz : popMax A.tm.m=0 := by omega
  rw [hz,mul_zero] at h
  norm_num at h

theorem arbitrary_runtime_lower_bound {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    ∃ w : Palavra, w.length = 1+(n+1)*popMax A.tm.m ∧ n < runtime A w := by
  let w : Palavra := List.replicate (1+(n+1)*popMax A.tm.m) false
  refine ⟨w,by simp [w],?_⟩
  have h : 1+(n+1)*popMax A.tm.m ≤ 1+runtime A w*popMax A.tm.m := by
    calc 1+(n+1)*popMax A.tm.m = w.length := by simp [w]
      _ ≤ _ := runtime_linear_floor A w
  by_contra! hn
  have hm := Nat.mul_le_mul_right (popMax A.tm.m) hn
  have hp := popMax_pos A
  rw [Nat.add_mul,one_mul] at h
  omega

#print axioms pops
#print axioms actualFlow
#print axioms actualFlow_bounds
#print axioms actualFlow_conservation
#print axioms tam_stepAux_loss
#print axioms popMax
#print axioms tam_step_loss
#print axioms tam_iterate_loss
#print axioms entrada_le
#print axioms runtime_linear_floor
#print axioms popMax_pos
#print axioms arbitrary_runtime_lower_bound
end MCore.Accumulated

namespace MCore.Accumulated
open ATK.LigacaoPNP MCore.Frontier ATK.ComposicaoTM2
open Turing Computability StateTransition Function
open Turing.TM2.Stmt
set_option maxHeartbeats 4000000

section ExactRun
variable {K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*} {Λ σ : Type*} [Fintype Λ]

/-- An exact n-step execution paired with both cumulative symbol counts.
None is the absence of an n-step execution, not a zero count. -/
def runFlow (m : Λ → Turing.TM2.Stmt Γ Λ σ) :
    ℕ → Turing.TM2.Cfg Γ Λ σ → Option (Turing.TM2.Cfg Γ Λ σ × ℕ × ℕ)
  | 0,c => some (c,0,0)
  | n+1,c => match c.l with
    | none => none
    | some l =>
      let p := actualFlow (m l) c.var c.stk
      (runFlow m n (Turing.TM2.stepAux (m l) c.var c.stk)).map
        (fun ⟨b,P,Q⟩ => (b,p.1+P,p.2+Q))

theorem runFlow_exact (m : Λ → Turing.TM2.Stmt Γ Λ σ) :
    ∀ (n : ℕ) (a b : Turing.TM2.Cfg Γ Λ σ),
      (flip bind (Turing.TM2.step m))^[n] (some a) = some b →
      ∃ P Q : ℕ, runFlow m n a = some (b,P,Q) ∧
        tam a.stk+P=tam b.stk+Q ∧ P≤n*pushMax m ∧ Q≤n*popMax m := by
  intro n
  induction n with
  | zero =>
    intro a b h
    simp only [iterate_zero,id,Option.some.injEq] at h
    subst h
    exact ⟨0,0,by simp [runFlow]⟩
  | succ n ih =>
    intro a b h
    rcases a with ⟨_ | l,v,S⟩
    · rw [iterate_succ_apply] at h
      change (flip bind (Turing.TM2.step m))^[n] none = some b at h
      rw [iterate_none] at h
      contradiction
    · rw [iterate_succ_apply] at h
      change (flip bind (Turing.TM2.step m))^[n] (some (Turing.TM2.stepAux (m l) v S)) = some b at h
      obtain ⟨P,Q,hPQ,hbal,hP,hQ⟩ := ih _ _ h
      let p := actualFlow (m l) v S
      have hp := actualFlow_conservation (m l) v S
      have hpb := actualFlow_bounds (m l) v S
      have hpl : p.1≤pushMax m :=
        hpb.1.trans (Finset.le_sup (f:=fun l => pushes (m l)) (Finset.mem_univ l))
      have hql : p.2≤popMax m :=
        hpb.2.trans (Finset.le_sup (f:=fun l => pops (m l)) (Finset.mem_univ l))
      refine ⟨p.1+P,p.2+Q,?_⟩
      constructor
      · simp only [runFlow,hPQ,Option.map_some,p]
      · change tam S+(p.1+P)=tam b.stk+(p.2+Q) ∧ _ ∧ _
        change tam S+p.1=tam (Turing.TM2.stepAux (m l) v S).stk+p.2 at hp
        refine ⟨by omega,?_,?_⟩
        · rw [Nat.add_mul,one_mul]; omega
        · rw [Nat.add_mul,one_mul]; omega

/-- A true halt fixes the index of the execution uniquely: no later step
can retain a halted configuration. -/
theorem halted_iteration_unique (m : Λ → Turing.TM2.Stmt Γ Λ σ)
    (a b c : Turing.TM2.Cfg Γ Λ σ) (n k : ℕ)
    (hb : (flip bind (Turing.TM2.step m))^[n] (some a) = some b)
    (hc : (flip bind (Turing.TM2.step m))^[k] (some a) = some c)
    (hbl : b.l=none) (hcl : c.l=none) : n=k := by
  have impossible (i j : ℕ) (u v : Turing.TM2.Cfg Γ Λ σ)
      (hi : (flip bind (Turing.TM2.step m))^[i] (some a) = some u)
      (hj : (flip bind (Turing.TM2.step m))^[j] (some a) = some v)
      (hl : u.l=none) (hlt : i<j) : False := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
    have hnone : flip bind (Turing.TM2.step m) (some u) = none := by
      change Turing.TM2.step m u=none
      rcases u with ⟨l,v,S⟩
      change l=none at hl
      subst l
      rfl
    rw [hd,show i+1+d=d+(1+i) by omega,iterate_add_apply,iterate_add_apply,hi,iterate_one,hnone,iterate_none] at hj
    contradiction
  rcases lt_trichotomy n k with h|h|h
  · exact False.elim (impossible n k b c hb hc hbl h)
  · exact h
  · exact False.elim (impossible k n c b hc hb hcl h)

end ExactRun

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

theorem runtime_exact_flow {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (w : Palavra) :
    ∃ P Q : ℕ,
      runFlow A.tm.m (runtime A w) (initList A.tm (List.map A.inputAlphabet.invFun (cod w))) =
        some (haltList A.tm (List.map A.outputAlphabet.invFun (encodeBool (χ w))),P,Q) ∧
      w.length+P=1+Q ∧ P≤runtime A w*pushMax A.tm.m ∧ Q≤runtime A w*popMax A.tm.m := by
  have h := (A.outputsFun w).evals_in_steps
  change (flip bind (Turing.TM2.step A.tm.m))^[runtime A w]
    (some (initList A.tm (List.map A.inputAlphabet.invFun (cod w)))) =
    some (haltList A.tm (List.map A.outputAlphabet.invFun (encodeBool (χ w)))) at h
  obtain ⟨P,Q,hf,hb,hP,hQ⟩ := runFlow_exact A.tm.m _ _ _ h
  rw [tam_initList,tam_haltList] at hb
  exact ⟨P,Q,hf,by simpa [cod,encodeBool] using hb,hP,hQ⟩

theorem runtime_eq_of_halting_execution {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ)
    (w : Palavra) (k : ℕ) (b : A.tm.Cfg)
    (hb : (flip bind (Turing.TM2.step A.tm.m))^[k]
      (some (initList A.tm (List.map A.inputAlphabet.invFun (cod w)))) = some b)
    (hl : b.l=none) : runtime A w=k := by
  have h := (A.outputsFun w).evals_in_steps
  change (flip bind (Turing.TM2.step A.tm.m))^[runtime A w]
    (some (initList A.tm (List.map A.inputAlphabet.invFun (cod w)))) =
    some (haltList A.tm (List.map A.outputAlphabet.invFun (encodeBool (χ w)))) at h
  exact halted_iteration_unique A.tm.m _ _ _ _ _ h hb rfl hl

#print axioms runFlow
#print axioms runFlow_exact
#print axioms halted_iteration_unique
#print axioms runtime_exact_flow
#print axioms runtime_eq_of_halting_execution
end MCore.Accumulated

namespace MCore.Accumulated
open ATK.LigacaoPNP MCore.Frontier
open Turing Computability StateTransition
open Filter Set
set_option maxHeartbeats 4000000
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The exact finite fibre of all words of length n, not a sampled subset. -/
noncomputable def wordsOfLength (n : ℕ) : Finset Palavra :=
  (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

theorem mem_wordsOfLength {n : ℕ} {w : Palavra} :
    w ∈ wordsOfLength n ↔ w.length=n := by
  unfold wordsOfLength
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f,_,rfl⟩
    exact List.length_ofFn
  · intro h
    subst n
    exact ⟨w.get,Finset.mem_univ _,List.ofFn_get w⟩

theorem wordsOfLength_card (n : ℕ) : (wordsOfLength n).card=2^n := by
  unfold wordsOfLength
  rw [Finset.card_image_of_injective _ List.ofFn_injective,Finset.card_univ,Fintype.card_fun]
  simp

theorem wordsOfLength_nonempty (n : ℕ) : (wordsOfLength n).Nonempty :=
  ⟨List.replicate n false,mem_wordsOfLength.mpr (by simp)⟩

/-- Worst-case actual halting time on the whole length fibre, attained. -/
noncomputable def worstRuntime {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) : ℕ :=
  (wordsOfLength n).sup (runtime A)

theorem runtime_le_worst {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (w : Palavra) :
    runtime A w ≤ worstRuntime A w.length :=
  Finset.le_sup (mem_wordsOfLength.mpr rfl)

theorem worstRuntime_attained {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    ∃ w : Palavra, w.length=n ∧ runtime A w=worstRuntime A n := by
  obtain ⟨w,hw,he⟩ := Finset.exists_mem_eq_sup (wordsOfLength n) (wordsOfLength_nonempty n) (runtime A)
  exact ⟨w,mem_wordsOfLength.mp hw,he.symm⟩

theorem worstRuntime_floor {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    n ≤ 1+worstRuntime A n * popMax A.tm.m := by
  obtain ⟨w,hw,hr⟩ := worstRuntime_attained A n
  simpa only [hw,hr] using runtime_linear_floor A w

/-- Minimal exact shifted-power exponent on each finite length fibre. -/
noncomputable def lengthExponent {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) : ℕ :=
  exponentBudget n (worstRuntime A n)

theorem lengthExponent_le_iff {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n K : ℕ) :
    lengthExponent A n ≤ K ↔ ∀ w : Palavra, w.length=n → 1+runtime A w≤(n+2)^K := by
  unfold lengthExponent
  rw [exponentBudget_le_iff]
  constructor
  · intro h w hw
    have ht := runtime_le_worst A w
    rw [hw] at ht
    exact (Nat.add_le_add_left ht 1).trans h
  · intro h
    obtain ⟨w,hw,hr⟩ := worstRuntime_attained A n
    rw [←hr]
    exact h w hw

theorem all_length_exponents_iff_tolerance {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (K : ℕ) :
    (∀ n, lengthExponent A n≤K) ↔ ∀ w, 1/((K:ℚ)+1)≤machineTolerance A w := by
  constructor
  · intro h w
    apply (tolerance_threshold _ _ _).mpr
    exact (lengthExponent_le_iff A w.length K).mp (h w.length) w rfl
  · intro h n
    apply (lengthExponent_le_iff A n K).mpr
    intro w hw
    have ht := (tolerance_threshold w.length (runtime A w) K).mp (h w)
    rwa [hw] at ht

/-- Canonical length-prefix record of exact integer exponents. -/
noncomputable def lengthRecord {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) : ℕ :=
  (Finset.range (n+1)).sup (lengthExponent A)

theorem lengthExponent_le_record {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) {i n : ℕ} (h : i≤n) :
    lengthExponent A i≤lengthRecord A n :=
  Finset.le_sup (Finset.mem_range.mpr (by omega))

theorem lengthRecord_mono {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) :
    Monotone (lengthRecord A) := by
  intro m n h
  apply Finset.sup_le
  intro i hi
  exact lengthExponent_le_record A (by have := Finset.mem_range.mp hi; omega)

theorem lengthRecord_attained {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    ∃ i≤n, lengthRecord A n=lengthExponent A i := by
  have hn : (Finset.range (n+1)).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup (Finset.range (n+1)) hn (lengthExponent A)
  exact ⟨i,by have := Finset.mem_range.mp hi; omega,he⟩

/-- The record's exponent is attained by an actual input and precisely
controls all inputs of length at most n. -/
theorem lengthRecord_le_iff {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n K : ℕ) :
    lengthRecord A n≤K ↔ ∀ w : Palavra, w.length≤n →
      1/((K:ℚ)+1)≤machineTolerance A w := by
  constructor
  · intro h w hw
    have he := (lengthExponent_le_record A hw).trans h
    apply (tolerance_threshold _ _ _).mpr
    exact (lengthExponent_le_iff A w.length K).mp he w rfl
  · intro h
    apply Finset.sup_le
    intro i hi
    apply (lengthExponent_le_iff A i K).mpr
    intro w hw
    have hwi : w.length≤n := by have := Finset.mem_range.mp hi; omega
    have hh := (tolerance_threshold w.length (runtime A w) K).mp (h w hwi)
    rwa [hw] at hh

/-- Finite initial lengths have a genuine finite maximum, so eventual
polynomiality is equivalent to the original all-input obligation. -/
theorem eventual_length_bound_iff {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) :
    (∃ K N : ℕ, ∀ n≥N, lengthExponent A n≤K) ↔ ∃ K : ℕ,∀ n,lengthExponent A n≤K := by
  constructor
  · rintro ⟨K,N,h⟩
    refine ⟨max K (lengthRecord A N),fun n => ?_⟩
    by_cases hn : N≤n
    · exact (h n hn).trans (le_max_left _ _)
    · exact (lengthExponent_le_record A (by omega : n≤N)).trans (le_max_right _ _)
  · rintro ⟨K,h⟩
    exact ⟨K,0,fun n _ => h n⟩

/-- The exact unboundedness obligation can only be witnessed by arbitrarily
large lengths, not a finite prefix of a word enumeration. -/
theorem no_uniform_tolerance_iff_length_spikes {χ : Palavra → Bool}
    (A : TM2Computable cod encodeBool χ) :
    (¬ ∃ K : ℕ,∀ w,1/((K:ℚ)+1)≤machineTolerance A w) ↔
      ∀ K N : ℕ,∃ n≥N,K<lengthExponent A n := by
  have he : (∃ K : ℕ,∀ w,1/((K:ℚ)+1)≤machineTolerance A w) ↔
      ∃ K : ℕ,∀ n,lengthExponent A n≤K :=
    exists_congr fun K => (all_length_exponents_iff_tolerance A K).symm
  rw [he,←eventual_length_bound_iff]
  push Not
  rfl

theorem native_not_EmP_iff_length_spikes (L : Linguagem) :
    ¬ EmPQ L ↔ ∀ χ : Palavra → Bool, (∀ w,w∈L ↔ χ w=true) →
      ∀ A : TM2Computable cod encodeBool χ,∀ K N : ℕ,∃ n≥N,K<lengthExponent A n := by
  rw [native_EmP_iff_tolerance]
  push Not
  exact forall_congr' fun χ => imp_congr_right fun _ => forall_congr' fun A => by
    have h := no_uniform_tolerance_iff_length_spikes A
    push Not at h
    exact h

theorem length_spikes_attained {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ)
    (h : ∀ K N : ℕ,∃ n≥N,K<lengthExponent A n) :
    ∀ K N : ℕ,∃ w : Palavra, N≤w.length ∧ (w.length+2)^K<1+runtime A w := by
  intro K N
  obtain ⟨n,hn,hk⟩ := h K N
  obtain ⟨w,hw,hr⟩ := worstRuntime_attained A n
  refine ⟨w,by omega,?_⟩
  have he : ¬ lengthExponent A n≤K := by omega
  unfold lengthExponent at he
  rw [exponentBudget_le_iff] at he
  rw [hw,hr]
  exact lt_of_not_ge he

/-- A monotone integer record tends to +infinity exactly on the actual
unbounded-length exponent branch. -/
theorem lengthRecord_tendsto_iff_spikes {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) :
    Tendsto (lengthRecord A) atTop atTop ↔ ∀ K N : ℕ,∃ n≥N,K<lengthExponent A n := by
  constructor
  · intro h
    apply (no_uniform_tolerance_iff_length_spikes A).mp
    rintro ⟨K,hK⟩
    have he := (all_length_exponents_iff_tolerance A K).mpr hK
    have hb (n : ℕ) : lengthRecord A n≤K := by
      apply Finset.sup_le
      intro i _
      exact he i
    obtain ⟨i,hi⟩ := tendsto_atTop_atTop.mp h (K+1)
    have hh := hi i le_rfl
    have hh' := hb i
    omega
  · intro h
    apply tendsto_atTop_atTop.mpr
    intro K
    obtain ⟨n,_,hn⟩ := h K 0
    exact ⟨n,fun m hm => hn.le.trans (lengthExponent_le_record A hm)⟩

#print axioms wordsOfLength
#print axioms mem_wordsOfLength
#print axioms wordsOfLength_card
#print axioms wordsOfLength_nonempty
#print axioms worstRuntime
#print axioms runtime_le_worst
#print axioms worstRuntime_attained
#print axioms worstRuntime_floor
#print axioms lengthExponent
#print axioms lengthExponent_le_iff
#print axioms all_length_exponents_iff_tolerance
#print axioms lengthRecord
#print axioms lengthExponent_le_record
#print axioms lengthRecord_mono
#print axioms lengthRecord_attained
#print axioms lengthRecord_le_iff
#print axioms eventual_length_bound_iff
#print axioms no_uniform_tolerance_iff_length_spikes
#print axioms native_not_EmP_iff_length_spikes
#print axioms length_spikes_attained
#print axioms lengthRecord_tendsto_iff_spikes
end MCore.Accumulated

namespace MCore.Accumulated
open ATK.LigacaoPNP MCore.Frontier
open Turing Computability StateTransition Filter Topology Set
set_option maxHeartbeats 4000000

theorem lengthRecord_attained_word {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    ∃ w : Palavra, w.length≤n ∧ exponentBudget w.length (runtime A w)=lengthRecord A n := by
  obtain ⟨i,hi,he⟩ := lengthRecord_attained A n
  obtain ⟨w,hw,hr⟩ := worstRuntime_attained A i
  refine ⟨w,by omega,?_⟩
  rw [hw,hr,he]
  rfl

/-- Minimal tolerance at the complete length-prefix, with no missing words. -/
noncomputable def recordTolerance {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) : ℝ :=
  1 / ((lengthRecord A n : ℝ)+1)

theorem recordTolerance_pos {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    0<recordTolerance A n := by unfold recordTolerance; positivity

theorem recordTolerance_antitone {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) :
    Antitone (recordTolerance A) := by
  intro m n h
  unfold recordTolerance
  have hh : (lengthRecord A m : ℝ) ≤ (lengthRecord A n : ℝ) := by
    exact_mod_cast lengthRecord_mono A h
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

theorem recordTolerance_is_min {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    (∀ w : Palavra,w.length≤n → recordTolerance A n≤(machineTolerance A w : ℝ)) ∧
      ∃ w : Palavra,w.length≤n ∧ recordTolerance A n=(machineTolerance A w : ℝ) := by
  constructor
  · intro w hw
    have h := (lengthRecord_le_iff A n (lengthRecord A n)).mp le_rfl w hw
    have hr := (Rat.cast_le (K:=ℝ)).mpr h
    simpa [recordTolerance] using hr
  · obtain ⟨w,hw,h⟩ := lengthRecord_attained_word A n
    refine ⟨w,hw,?_⟩
    unfold recordTolerance machineTolerance tolerance
    rw [h]
    push_cast
    rfl

/-- Relative loss is an exact directed difference of integer exponents over
the new positive record. Neither exponential growth nor logs are assumed. -/
theorem recordTolerance_drop_exact {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    drop (recordTolerance A) n =
      ((lengthRecord A (n+1):ℝ)-(lengthRecord A n :ℝ))/((lengthRecord A (n+1):ℝ)+1) := by
  have h0 : (lengthRecord A n : ℝ)+1 ≠ 0 := by positivity
  have h1 : (lengthRecord A (n+1):ℝ)+1 ≠ 0 := by positivity
  unfold drop recordTolerance
  field_simp
  ring

theorem recordTolerance_drop_zero_iff {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    drop (recordTolerance A) n=0 ↔ lengthRecord A (n+1)=lengthRecord A n := by
  rw [recordTolerance_drop_exact]
  have h : (lengthRecord A (n+1):ℝ)+1 ≠ 0 := by positivity
  rw [div_eq_zero_iff,or_iff_left h,sub_eq_zero]
  exact_mod_cast (Iff.rfl : lengthRecord A (n+1)=lengthRecord A n ↔ _)

theorem recordTolerance_drop_pos_iff {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (n : ℕ) :
    0<drop (recordTolerance A) n ↔ lengthRecord A n<lengthRecord A (n+1) := by
  rw [recordTolerance_drop_exact,div_pos_iff_of_pos_right (by positivity),sub_pos]
  norm_cast

/-- The exact zero limit is equivalent to unbounded natural record; a
finite prefix never yields a zero tolerance. -/
theorem recordTolerance_tendsto_zero_of_spikes {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ)
    (h : ∀ K N : ℕ,∃ n≥N,K<lengthExponent A n) :
    Tendsto (recordTolerance A) atTop (𝓝 0) := by
  have ht := (lengthRecord_tendsto_iff_spikes A).mpr h
  have hc : Tendsto (fun n => (lengthRecord A n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have hd : Tendsto (fun n => (lengthRecord A n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) hc
  change Tendsto (fun n => 1/((lengthRecord A n : ℝ)+1)) atTop (𝓝 0)
  convert hd.inv_tendsto_atTop using 1
  ext n
  change 1/((lengthRecord A n : ℝ)+1) = ((lengthRecord A n : ℝ)+1)⁻¹
  rw [one_div]

#print axioms lengthRecord_attained_word
#print axioms recordTolerance
#print axioms recordTolerance_pos
#print axioms recordTolerance_antitone
#print axioms recordTolerance_is_min
#print axioms recordTolerance_drop_exact
#print axioms recordTolerance_drop_zero_iff
#print axioms recordTolerance_drop_pos_iff
#print axioms recordTolerance_tendsto_zero_of_spikes
end MCore.Accumulated
