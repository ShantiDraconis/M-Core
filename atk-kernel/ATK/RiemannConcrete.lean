import Mathlib.Data.EReal.Basic
import ATK.IndeterminacyStates
import ATK.OrientedZero

/-!
# ATK — Propriedades provadas da família concreta de Báez-Duarte (rumo à obrigação O1)

Fatos **incondicionais** sobre `D_N = inf_c ‖χ − Σ_{k≤N} c_k ρ_k‖²` (definido em
`ATK.Conditional.Riemann`, com `ρ_k(t) = {1/(k t)}`), verificados pelo kernel:

* `residualSq_extend`: acrescentar um gerador com coeficiente 0 não muda o resíduo;
* `DN_antitone`: `D_{N+1} ≤ D_N` — a sequência concreta é decrescente;
* `DN_le_DN_zero`, `DN_zero_le_one`: `D_N ≤ D_0 ≤ ‖χ‖² = 1`;
* `DN_tendsto_iInf`: `D_N` **converge**, e o limite é `D_∞ = inf_N D_N`;
* `O1_iff_iInf_zero`: a obrigação O1 (`D_N → 0`) equivale a `D_∞ = 0`;
* `O1_iff_dissipacao`: e equivale à dissipação total `Σ (D_n − D_{n+1}) = D_0`.

O que continua aberto é exatamente `D_∞ = 0` (equivalente a RH pelo critério de Nyman–Beurling–
Báez-Duarte). Nada aqui assume RH.
-/

open Filter Topology Set MeasureTheory

namespace ATK.RiemannConcrete

open ATK.Conditional.Riemann


theorem residualSq_nonneg (N : ℕ) (c : Fin N → ℝ) : 0 ≤ residualSq N c :=
  integral_nonneg fun _ => sq_nonneg _

theorem residualSq_nonnegQ (N : ℕ) (c : Fin N → ℝ) : 0 ≤ residualSq N c := by
  first
  | exact residualSq_nonneg
  | (apply residualSq_nonneg <;> assumption)

theorem DN_le_residualSq (N : ℕ) (c : Fin N → ℝ) : DN N ≤ residualSq N c :=
  ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact residualSq_nonneg N c⟩ c

theorem DN_le_residualSqQ (N : ℕ) (c : Fin N → ℝ) : DN N ≤ residualSq N c := by
  first
  | exact DN_le_residualSq
  | (apply DN_le_residualSq <;> assumption)

/-- Acrescentar o gerador `ρ_{N+1}` com coeficiente 0 não muda o resíduo. -/
theorem residualSq_extend (N : ℕ) (c : Fin N → ℝ) :
    residualSq (N + 1) (Fin.snoc c 0) = residualSq N c := by
  unfold residualSq
  congr 1
  funext t
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem residualSq_extendQ (N : ℕ) (c : Fin N → ℝ) :
    residualSq (N + 1) (Fin.snoc c 0) = residualSq N c := by
  first
  | exact residualSq_extend
  | (apply residualSq_extend <;> assumption)

/-- **`D_N` é decrescente.** -/
theorem DN_antitone : Antitone DN := by
  refine antitone_nat_of_succ_le fun N => le_ciInf fun c => ?_
  exact (DN_le_residualSq (N + 1) (Fin.snoc c 0)).trans_eq (residualSq_extend N c)

theorem DN_antitoneQ : Antitone DN := by
  first
  | exact DN_antitone
  | (apply DN_antitone <;> assumption)

theorem DN_le_DN_zero (N : ℕ) : DN N ≤ DN 0 := DN_antitone (Nat.zero_le N)

/-- `D_0 = ‖χ‖² ≤ 1`. -/
theorem DN_zero_le_one : DN 0 ≤ 1 := by
  refine (DN_le_residualSq 0 Fin.elim0).trans (le_of_eq ?_)
  unfold residualSq chi
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  have hsq : (fun t : ℝ => (Set.indicator (Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ)) t) ^ 2) =
      Set.indicator (Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ)) := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht]
  rw [hsq, integral_indicator measurableSet_Ioc]
  simp only [integral_const, smul_eq_mul, mul_one]
  rw [Measure.restrict_restrict measurableSet_Ioc]
  have : Ioc (0 : ℝ) 1 ∩ Ioi 0 = Ioc 0 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; constructor
    · rintro ⟨h, -⟩; exact h
    · intro h; exact ⟨h, h.1⟩
  rw [this]
  simp

theorem DN_le_one (N : ℕ) : DN N ≤ 1 := (DN_le_DN_zero N).trans DN_zero_le_one


/-- **`D_N` converge**, e o limite é `D_∞ = inf_N D_N`. -/
theorem DN_tendsto_iInf : Tendsto DN atTop (𝓝 (⨅ N, DN N)) :=
  tendsto_atTop_ciInf DN_antitone ⟨0, by rintro _ ⟨N, rfl⟩; exact DN_nonneg N⟩

theorem DN_tendsto_iInfQ : Tendsto DN atTop (𝓝 (⨅ N, DN N)) := by
  first
  | exact DN_tendsto_iInf
  | (apply DN_tendsto_iInf <;> assumption)

/-- **O1 ⟺ `D_∞ = 0`.** -/
theorem O1_iff_iInf_zero : Tendsto DN atTop (𝓝 0) ↔ ⨅ N, DN N = 0 := by
  constructor
  · intro h; exact tendsto_nhds_unique DN_tendsto_iInf h
  · intro h; rw [← h]; exact DN_tendsto_iInf

theorem O1_iff_iInf_zeroQ : Tendsto DN atTop (𝓝 0) ↔ ⨅ N, DN N = 0 := by
  first
  | exact O1_iff_iInf_zero
  | (apply O1_iff_iInf_zero <;> assumption)

/-- **O1 ⟺ dissipação total** da sequência concreta. -/
theorem O1_iff_dissipacao :
    HasSum (fun n => DN n - DN (n + 1)) (DN 0) ↔ Tendsto DN atTop (𝓝 0) :=
  ATK.IndeterminacyStates.dissipacao_iff_limite_zero DN_antitone

/-- RH pela ponte de Báez-Duarte a partir de `D_∞ = 0`. -/
theorem riemann_de_iInf_zero (hB : BaezDuarteCriterion) (h : ⨅ N, DN N = 0) :
    RiemannHypothesis :=
  hB (O1_iff_iInf_zero.mpr h)


/-- Any positive uniform floor bounds the total normalized loss.
    This uses the concrete DN, not an abstract surrogate. -/
theorem DN_relative_loss_bound (L : ℝ) (hL : 0 < L)
    (floor : ∀ n, L ≤ DN n) (N : ℕ) :
    L * (∑ n ∈ Finset.range N, (1 - DN (n+1) / DN n)) ≤ DN 0 - DN N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hp : 0 < DN N := lt_of_lt_of_le hL (floor N)
    have hd : DN (N+1) ≤ DN N := DN_antitone (Nat.le_succ N)
    have hn : 0 ≤ 1 - DN (N+1) / DN N := by
      have hh : DN (N+1) / DN N ≤ 1 := (div_le_iff₀ hp).2 (by simpa using hd)
      linarith
    have he : DN N * (1 - DN (N+1) / DN N) = DN N - DN (N+1) := by
      field_simp [ne_of_gt hp] <;> ring
    have hh := mul_le_mul_of_nonneg_right (floor N) hn
    rw [he] at hh
    rw [Finset.sum_range_succ, mul_add]
    linarith

#print axioms DN_relative_loss_bound


/-- Concrete terminal reduction: unbounded normalized dissipation excludes
    a positive infimum of the actual Baez-Duarte residual. -/
theorem DN_iInf_zero_of_unbounded_relative_loss
    (h : ∀ B : ℝ, ∃ N : ℕ,
      B < ∑ n ∈ Finset.range N, (1 - DN (n+1) / DN n)) :
    (⨅ n, DN n) = 0 := by
  have hb : BddBelow (Set.range DN) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact DN_nonneg n⟩
  have hn : 0 ≤ ⨅ n, DN n := le_ciInf DN_nonneg
  by_contra hne
  have hp : 0 < ⨅ n, DN n := lt_of_le_of_ne hn (Ne.symm hne)
  obtain ⟨N, hN⟩ := h (DN 0 / (⨅ n, DN n))
  have hh := DN_relative_loss_bound (⨅ n, DN n) hp
    (fun n => ciInf_le hb n) N
  have hm := (div_lt_iff₀ hp).mp hN
  rw [mul_comm (⨅ n, DN n)] at hh
  linarith [DN_nonneg N]

#print axioms DN_iInf_zero_of_unbounded_relative_loss


/-- Finite error-budget bound for the actual antitone Baez-Duarte defect.
    No division by DN, no positivity assumption on DN, and no summability
    assumption on e. The denominator one plus cumulative compression
    remains strictly positive even at an exact zero of the defect. -/
theorem DN_weighted_error_budget (a e : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hr : ∀ n, DN (n+1) ≤ (1-a n) * DN n + e n)
    (N : ℕ) :
    DN N * (1 + ∑ n ∈ Finset.range N, a n) ≤
      DN 0 + ∑ n ∈ Finset.range N, e n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hm : DN (N+1) ≤ DN N := DN_antitoneQ (Nat.le_succ N)
    have hA : 0 ≤ ∑ n ∈ Finset.range N, a n :=
      Finset.sum_nonneg fun n _ => ha n
    have hmul := mul_le_mul_of_nonneg_right hm (show 0 ≤ ∑ n ∈ Finset.range N, a n from hA)
    have hstep := hr N
    have hnew := mul_le_mul_of_nonneg_right hm (ha N)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    nlinarith only [ih, hmul, hstep, hnew]

/-- An exact rational/real upper bound, including a finite exact-zero case. -/
theorem DN_le_weighted_error_ratio (a e : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hr : ∀ n, DN (n+1) ≤ (1-a n) * DN n + e n)
    (N : ℕ) :
    DN N ≤ (DN 0 + ∑ n ∈ Finset.range N, e n) /
      (1 + ∑ n ∈ Finset.range N, a n) := by
  have hA : 0 ≤ ∑ n ∈ Finset.range N, a n :=
    Finset.sum_nonneg fun n _ => ha n
  exact (le_div_iff₀ (by linarith : 0 < 1 + ∑ n ∈ Finset.range N, a n)).2
    (DN_weighted_error_budget a e ha hr N)

/-- The error need not be summable: a sequence of certified finite
    budgets arbitrarily small relative to cumulative compression suffices. -/
theorem DN_iInf_zero_of_weighted_error_budget (a e : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hr : ∀ n, DN (n+1) ≤ (1-a n) * DN n + e n)
    (hbudget : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      DN 0 + ∑ n ∈ Finset.range N, e n <
        ε * (1 + ∑ n ∈ Finset.range N, a n)) :
    (⨅ N, DN N) = 0 := by
  have hb : BddBelow (Set.range DN) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact DN_nonneg n⟩
  have hnon : 0 ≤ ⨅ N, DN N := le_ciInf DN_nonneg
  by_contra hn
  have hp : 0 < ⨅ N, DN N := lt_of_le_of_ne hnon (Ne.symm hn)
  obtain ⟨N,hN⟩ := hbudget _ hp
  have hA : 0 ≤ ∑ n ∈ Finset.range N, a n :=
    Finset.sum_nonneg fun n _ => ha n
  have hl : (⨅ N, DN N) ≤ DN N := ciInf_le hb N
  have hm := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 1 + ∑ n ∈ Finset.range N, a n by linarith)
  have hu := DN_weighted_error_budget a e ha hr N
  exact (not_lt_of_ge (hm.trans hu)) hN

#print axioms DN_weighted_error_budget
#print axioms DN_le_weighted_error_ratio
#print axioms DN_iInf_zero_of_weighted_error_budget



/-- Exact signed discrepancy: no truncation, absolute value or artificial zero.
    Negative values mean excess compression, positive values a deficit. -/
noncomputable def DN_exactError (a : ℕ → ℝ) (n : ℕ) : ℝ :=
    DN (n+1) - (1-a n) * DN n

theorem DN_exactError_identity (a : ℕ → ℝ) (n : ℕ) :
    DN (n+1) = (1-a n)*DN n + DN_exactError a n := by
  unfold DN_exactError
  ring

theorem DN_exactError_recurrence (a : ℕ → ℝ) (n : ℕ) :
    DN (n+1) ≤ (1-a n)*DN n + DN_exactError a n :=
  le_of_eq (DN_exactError_identity a n)

theorem DN_exactError_minimal (a : ℕ → ℝ) (n : ℕ) (e : ℝ)
    (hr : DN (n+1) ≤ (1-a n)*DN n + e) :
    DN_exactError a n ≤ e := by
  unfold DN_exactError
  linarith

theorem DN_exactError_le (a : ℕ → ℝ) (n : ℕ) :
    DN_exactError a n ≤ a n * DN n := by
  unfold DN_exactError
  have hm : DN (n+1) ≤ DN n := DN_antitoneQ (Nat.le_succ n)
  linarith

theorem DN_exactError_zero_iff (a : ℕ → ℝ) (n : ℕ) :
    DN_exactError a n = 0 ↔ DN (n+1) = (1-a n)*DN n :=
  sub_eq_zero

/-- The three signed outcomes preserve the actual value. The middle case
    carries the residual-origin exact zero and its equality proof. -/
inductive DNErrorClass (a : ℕ → ℝ) (n : ℕ) where
  | surplus : DN_exactError a n < 0 → DNErrorClass a n
  | balanced : (z : ATK.OrientedZero.TaggedZero) →
      z.value = DN_exactError a n → DNErrorClass a n
  | deficit : 0 < DN_exactError a n → DNErrorClass a n

noncomputable def DN_errorClass (a : ℕ → ℝ) (n : ℕ) : DNErrorClass a n := by
  classical
  exact if hp : 0 < DN_exactError a n then .deficit hp
    else if hn : DN_exactError a n < 0 then .surplus hn
    else .balanced ⟨.residual, DN_exactError a n,
      le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)⟩ rfl

/-- A real zero of DN itself persists, not merely a classified rate error. -/
theorem DN_exact_zero_persists {m n : ℕ}
    (hm : DN m = 0) (hmn : m ≤ n) : DN n = 0 := by
  apply le_antisymm _ (DN_nonneg n)
  rw [← hm]
  exact DN_antitoneQ hmn

noncomputable def DN_tagged_residual_zero (n : ℕ) (h : DN n = 0) :
    ATK.OrientedZero.TaggedZero :=
  ⟨.residual, DN n, h⟩

theorem DN_iInf_zero_of_exact_error_budget (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hbudget : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      DN 0 + ∑ n ∈ Finset.range N, DN_exactError a n <
        ε * (1 + ∑ n ∈ Finset.range N, a n)) :
    (⨅ N, DN N) = 0 :=
  DN_iInf_zero_of_weighted_error_budget a (DN_exactError a) ha
    (DN_exactError_recurrence a) hbudget

#print axioms DN_exactError_identity
#print axioms DN_exactError_recurrence
#print axioms DN_exactError_minimal
#print axioms DN_exactError_le
#print axioms DN_exactError_zero_iff
#print axioms DN_errorClass
#print axioms DN_exact_zero_persists
#print axioms DN_tagged_residual_zero
#print axioms DN_iInf_zero_of_exact_error_budget


/-- Exact telescoping identity: the budget is a weighted mean, not an
    independent source of decay. -/
theorem DN_exact_budget_identity (a : ℕ → ℝ) (N : ℕ) :
    DN 0 + ∑ n ∈ Finset.range N, DN_exactError a n =
      DN N + ∑ n ∈ Finset.range N, a n * DN n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := DN_exactError_identity a N
    linarith only [ih, h]

theorem DN_exact_budget_upper (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    DN 0 + ∑ n ∈ Finset.range N, DN_exactError a n ≤
      DN 0 * (1 + ∑ n ∈ Finset.range N, a n) := by
  rw [DN_exact_budget_identity, mul_add, mul_one, Finset.mul_sum]
  apply add_le_add (DN_le_DN_zero N)
  apply Finset.sum_le_sum
  intro n hn
  rw [mul_comm (DN 0) (a n)]
  exact mul_le_mul_of_nonneg_left (DN_le_DN_zero n) (ha n)

/-- A positive uniform floor survives every nonnegative weighting. -/
theorem DN_exact_budget_floor (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (L : ℝ) (hL : ∀ n, L ≤ DN n) (N : ℕ) :
    L * (1 + ∑ n ∈ Finset.range N, a n) ≤
      DN 0 + ∑ n ∈ Finset.range N, DN_exactError a n := by
  rw [DN_exact_budget_identity, mul_add, mul_one, Finset.mul_sum]
  apply add_le_add (hL N)
  apply Finset.sum_le_sum
  intro n hn
  rw [mul_comm L (a n)]
  exact mul_le_mul_of_nonneg_left (hL n) (ha n)

#print axioms DN_exact_budget_identity
#print axioms DN_exact_budget_upper
#print axioms DN_exact_budget_floor


/-- Normalized exact budget, defined even when DN reaches an exact zero. -/
noncomputable def DN_normalizedBudget (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (DN 0 + ∑ n ∈ Finset.range N, DN_exactError a n) /
    (1 + ∑ n ∈ Finset.range N, a n)

theorem DN_normalizedBudget_bounds (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    DN N ≤ DN_normalizedBudget a N ∧ DN_normalizedBudget a N ≤ DN 0 := by
  have hp : 0 < 1 + ∑ n ∈ Finset.range N, a n := by
    have h := Finset.sum_nonneg (s := Finset.range N) (fun n _ => ha n)
    linarith
  unfold DN_normalizedBudget
  constructor
  · exact (le_div_iff₀ hp).2
      (DN_weighted_error_budget a (DN_exactError a) ha
        (DN_exactError_recurrence a) N)
  · exact (div_le_iff₀ hp).2 (DN_exact_budget_upper a ha N)

theorem DN_zero_weights_exact (N : ℕ) :
    DN_normalizedBudget (fun _ => 0) N = DN N := by
  unfold DN_normalizedBudget
  rw [DN_exact_budget_identity]
  simp

#print axioms DN_normalizedBudget_bounds
#print axioms DN_zero_weights_exact


/-- Eliminate the auxiliary weight search without changing the exact target. -/
theorem DN_budget_search_iff (ε : ℝ) :
    (∃ (N : ℕ) (a : ℕ → ℝ), (∀ n, 0 ≤ a n) ∧
      DN_normalizedBudget a N < ε) ↔ ∃ N : ℕ, DN N < ε := by
  constructor
  · rintro ⟨N, a, ha, h⟩
    exact ⟨N, lt_of_le_of_lt (DN_normalizedBudget_bounds a ha N).1 h⟩
  · rintro ⟨N, h⟩
    refine ⟨N, fun _ => 0, fun _ => le_rfl, ?_⟩
    rwa [DN_zero_weights_exact]

/-- Every positive uniform floor obstructs every weighted search. -/
theorem DN_budget_search_excluded (L : ℝ) (hL : ∀ n, L ≤ DN n) :
    ¬ ∃ (N : ℕ) (a : ℕ → ℝ), (∀ n, 0 ≤ a n) ∧
      DN_normalizedBudget a N < L := by
  rw [DN_budget_search_iff]
  rintro ⟨N, h⟩
  exact (not_lt_of_ge (hL N)) h

#print axioms DN_budget_search_iff
#print axioms DN_budget_search_excluded

end ATK.RiemannConcrete

#print axioms ATK.RiemannConcrete.residualSq_nonneg
#print axioms ATK.RiemannConcrete.DN_le_residualSq
#print axioms ATK.RiemannConcrete.residualSq_extend
#print axioms ATK.RiemannConcrete.DN_antitone
#print axioms ATK.RiemannConcrete.DN_le_DN_zero
#print axioms ATK.RiemannConcrete.DN_zero_le_one
#print axioms ATK.RiemannConcrete.DN_le_one
#print axioms ATK.RiemannConcrete.DN_tendsto_iInf
#print axioms ATK.RiemannConcrete.O1_iff_iInf_zero
#print axioms ATK.RiemannConcrete.O1_iff_dissipacao
#print axioms ATK.RiemannConcrete.riemann_de_iInf_zero


namespace ATK.RiemannConcrete
open ATK.Conditional.Riemann

noncomputable def exactCompression (n : ℕ) : ℝ :=
  if DN n = 0 then 1 else 1 - DN (n+1) / DN n

theorem exactCompression_bounds (n : ℕ) :
    0 ≤ exactCompression n ∧ exactCompression n ≤ 1 := by
  unfold exactCompression
  split
  · norm_num
  · rename_i hn
    have hp : 0 < DN n := lt_of_le_of_ne (DN_nonneg n) (Ne.symm hn)
    have hq : DN (n+1) / DN n ≤ 1 :=
      (div_le_iff₀ hp).2 (by simpa using DN_antitoneQ (Nat.le_succ n))
    have hq0 := div_nonneg (DN_nonneg (n+1)) (DN_nonneg n)
    constructor <;> linarith

theorem exactCompression_error_zero (n : ℕ) :
    DN_exactError exactCompression n = 0 := by
  unfold DN_exactError exactCompression
  split
  · rename_i hn
    rw [DN_exact_zero_persists hn (Nat.le_succ n), hn]
    ring
  · rename_i hn
    field_simp [hn] <;> ring

end ATK.RiemannConcrete
#print axioms ATK.RiemannConcrete.exactCompression_bounds
#print axioms ATK.RiemannConcrete.exactCompression_error_zero


namespace ATK.RiemannConcrete
open ATK.Conditional.Riemann

theorem exactCompression_step (n : ℕ) :
    DN (n+1) = (1-exactCompression n)*DN n :=
  (DN_exactError_zero_iff _ _).mp (exactCompression_error_zero n)

theorem exactCompression_product (N : ℕ) :
    DN N = DN 0 * ∏ n ∈ Finset.range N, (1-exactCompression n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [exactCompression_step N, ih, Finset.prod_range_succ]
    ring

theorem exactCompression_budget (N : ℕ) :
    DN N ≤ DN 0 / (1 + ∑ n ∈ Finset.range N, exactCompression n) := by
  have h := DN_le_weighted_error_ratio exactCompression (DN_exactError exactCompression)
    (fun n => (exactCompression_bounds n).1)
    (DN_exactError_recurrence exactCompression) N
  simpa only [exactCompression_error_zero, Finset.sum_const_zero, add_zero] using h

end ATK.RiemannConcrete
#print axioms ATK.RiemannConcrete.exactCompression_product
#print axioms ATK.RiemannConcrete.exactCompression_budget

namespace ATK.RiemannConcrete
open ATK.Conditional.Riemann

/-- Single remaining compression producer; all error parameters are absorbed. -/
def CompressionUnbounded : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, B < ∑ n ∈ Finset.range N, exactCompression n

theorem compression_to_terminal_residual (h : CompressionUnbounded) :
    (⨅ n, DN n) = 0 := by
  apply DN_iInf_zero_of_exact_error_budget exactCompression
    (fun n => (exactCompression_bounds n).1)
  intro ε hε
  obtain ⟨N, hN⟩ := h (DN 0 / ε)
  refine ⟨N, ?_⟩
  simp only [exactCompression_error_zero, Finset.sum_const_zero, add_zero]
  have hm := (div_lt_iff₀ hε).mp hN
  rw [mul_add, mul_one, mul_comm ε (∑ n ∈ Finset.range N, exactCompression n)]
  linarith

theorem compression_to_O1 (h : CompressionUnbounded) :
    Tendsto DN atTop (𝓝 0) :=
  O1_iff_iInf_zeroQ.mpr (compression_to_terminal_residual h)

theorem compression_to_RH (hB : BaezDuarteCriterion)
    (h : CompressionUnbounded) : RiemannHypothesis :=
  riemann_de_iInf_zero hB (compression_to_terminal_residual h)

#print axioms compression_to_terminal_residual
#print axioms compression_to_O1
#print axioms compression_to_RH
end ATK.RiemannConcrete

namespace ATK.RiemannConcrete
open ATK.Conditional.Riemann

/-- Finite natural index, real partial sum, and unbounded real direction
    are separate objects. No infinite index is used as a real number. -/
noncomputable def compressionPartialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, exactCompression n

theorem compressionPartialSum_step (N : ℕ) :
    compressionPartialSum (N+1) =
      compressionPartialSum N + exactCompression N := by
  exact Finset.sum_range_succ _ _

theorem compressionPartialSum_monotone : Monotone compressionPartialSum := by
  apply monotone_nat_of_le_succ
  intro n
  rw [compressionPartialSum_step]
  linarith [(exactCompression_bounds n).1]

theorem compression_unbounded_iff_no_real_ceiling :
    CompressionUnbounded ↔ ¬ ∃ B : ℝ, ∀ N, compressionPartialSum N ≤ B := by
  classical
  constructor
  · rintro h ⟨B, hB⟩
    obtain ⟨N, hN⟩ := h B
    exact (not_lt_of_ge (hB N)) hN
  · intro h B
    by_contra hn
    apply h
    exact ⟨B, fun N => le_of_not_gt (fun ht => hn ⟨N, ht⟩)⟩

#print axioms compressionPartialSum_step
#print axioms compressionPartialSum_monotone
#print axioms compression_unbounded_iff_no_real_ceiling
end ATK.RiemannConcrete


open Filter Topology
namespace ATK.RiemannConcrete

/-- The actual finite compression sums diverge precisely when their
    real-valued directed limit is atTop. -/
theorem compression_unbounded_iff_tendsto_atTop :
    CompressionUnbounded ↔ Tendsto compressionPartialSum atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun B => ?_
    obtain ⟨N,hN⟩ := h B
    exact eventually_atTop.2 ⟨N,fun n hn =>
      hN.le.trans (compressionPartialSum_monotone hn)⟩
  · intro h B
    obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_atTop.1 h (B+1))
    refine ⟨N,?_⟩
    change B < compressionPartialSum N
    linarith [hN N le_rfl]

/-- Infinite positive hyperreal values are not scalar ∞: the actual
    hyperreal of the sum trajectory has atTop as its standard filter. -/
theorem compression_unbounded_iff_hyperreal_atTop :
    CompressionUnbounded ↔
      (Hyperreal.ofSeq compressionPartialSum).Tendsto (atTop : Filter ℝ) := by
  constructor
  · intro h
    exact Hyperreal.tendsto_ofSeq.mpr
      ((compression_unbounded_iff_tendsto_atTop.mp h).mono_left Nat.hyperfilter_le_atTop)
  · intro h B
    have h' := Hyperreal.tendsto_ofSeq.mp h
    obtain ⟨N,hN⟩ := (tendsto_atTop.1 h' (B+1)).exists
    refine ⟨N,?_⟩
    change B < compressionPartialSum N
    linarith

/-- Every hyperinteger represented by a sequence infinite on the
    hyperfilter has an unbounded positive compression sum iff the
    original finite sums do. No identification of ordinals or reals. -/
theorem compression_unbounded_iff_all_infinite_index_traces :
    CompressionUnbounded ↔ ∀ u : ℕ → ℕ,
      Tendsto u (↑(hyperfilter ℕ) : Filter ℕ) atTop →
      (Hyperreal.ofSeq (compressionPartialSum ∘ u)).Tendsto (atTop : Filter ℝ) := by
  constructor
  · intro h u hu
    exact Hyperreal.tendsto_ofSeq.mpr
      ((compression_unbounded_iff_tendsto_atTop.mp h).comp hu)
  · intro h
    apply compression_unbounded_iff_hyperreal_atTop.mpr
    simpa only [Function.comp_id] using
      h id (tendsto_id.mono_left Nat.hyperfilter_le_atTop)

#print axioms compression_unbounded_iff_tendsto_atTop
#print axioms compression_unbounded_iff_hyperreal_atTop
#print axioms compression_unbounded_iff_all_infinite_index_traces
end ATK.RiemannConcrete

namespace ATK.RiemannConcrete
open Filter Topology

/-- The extended-real boundary is exactly top; it is not the value of an
    individual real or hyperreal term. -/
theorem compression_unbounded_iff_extended_sup :
    CompressionUnbounded ↔
      (⨆ N : ℕ, (compressionPartialSum N : EReal)) = ⊤ := by
  constructor
  · intro h
    by_contra hn
    let S : EReal := ⨆ N : ℕ, (compressionPartialSum N : EReal)
    have htop : S ≠ ⊤ := hn
    have hbot : S ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le
      (le_iSup (fun N : ℕ => (compressionPartialSum N : EReal)) 0))
    obtain ⟨N,hN⟩ := h S.toReal
    have hb : (compressionPartialSum N : EReal) ≤ S := le_iSup (fun n : ℕ => (compressionPartialSum n : EReal)) N
    rw [← EReal.coe_toReal htop hbot] at hb
    apply (not_lt_of_ge (EReal.coe_le_coe_iff.mp hb)) 
    exact hN
  · intro h B
    by_contra hn
    have hb : (⨆ N : ℕ, (compressionPartialSum N : EReal)) ≤ (B : EReal) := by
      apply iSup_le
      intro N
      exact EReal.coe_le_coe_iff.mpr (le_of_not_gt (fun ht => hn ⟨N,ht⟩))
    rw [h] at hb
    exact (not_le_of_gt (EReal.coe_lt_top B)) hb

#print axioms compression_unbounded_iff_extended_sup
end ATK.RiemannConcrete

namespace ATK.RiemannConcrete
open Filter Topology

/-- A hyperinteger is the germ of a natural-valued sequence over the same
    hyperfilter used by Mathlib hyperreals. Quantification is now over the
    quotient itself, not over a chosen representative. -/
theorem compression_unbounded_iff_hyperinteger_atTop :
    CompressionUnbounded ↔
      ∀ H : (↑(hyperfilter ℕ) : Filter ℕ).Germ ℕ,
        H.Tendsto atTop →
        (H.map compressionPartialSum).Tendsto (atTop : Filter ℝ) := by
  constructor
  · intro h H
    induction H using Filter.Germ.inductionOn with
    | h u =>
      intro hu
      change Tendsto u (↑(hyperfilter ℕ) : Filter ℕ) atTop at hu
      change (Hyperreal.ofSeq (compressionPartialSum ∘ u)).Tendsto (atTop : Filter ℝ)
      exact compression_unbounded_iff_all_infinite_index_traces.mp h u hu
  · intro h
    apply compression_unbounded_iff_all_infinite_index_traces.mpr
    intro u hu
    exact h (u : (↑(hyperfilter ℕ) : Filter ℕ).Germ ℕ) hu

#print axioms compression_unbounded_iff_hyperinteger_atTop
end ATK.RiemannConcrete
