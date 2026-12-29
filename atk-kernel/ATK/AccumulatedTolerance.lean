import ATK.RuntimeTolerance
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
