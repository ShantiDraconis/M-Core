import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Energia negativa de Hausdorff (álgebra finita)

Para uma sequência real `a` (no uso, `a n = m n / R ^ n`):
* `B a n k = Σ_{i=0}^{k} (-1)^i C(k,i) a (n+i)` (diferença `(I - S)^k a` em `n`);
* `W a N j = C(N,j) · B a j (N-j)`;
* `Σ_j W a N j = a 0`;
* `W a N j = ((N+1-j)/(N+1)) W a (N+1) j + ((j+1)/(N+1)) W a (N+1) (j+1)`;
* `ℰ_N = Σ_j max(0, -W a N j)`, `2ℰ_N = Σ_j |W a N j| - a 0` e `ℰ_N ≤ ℰ_{N+1}`;
* se `ℰ_N < ε` frequentemente para todo `ε > 0`, então `ℰ_N = 0` para todo `N`.

Nada aqui depende de RH: é álgebra finita sobre uma sequência real qualquer.
A equivalência "RH ⟺ ∃ R > 0, ℰ_N → 0" fica registrada como tentativa
(VERIFICATION_REQUIRED), não como teorema.
-/

namespace ATK.HausdorffVariation

theorem local_contraction (a b p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p*a+q*b| ≤ p*|a|+q*|b| := by
  calc
    |p*a+q*b| ≤ |p*a|+|q*b| := abs_add_le _ _
    _ = p*|a|+q*|b| := by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]

theorem negative_persists (a b : ℝ) (h : a+b < 0) : a < 0 ∨ b < 0 := by
  by_contra hn
  simp only [not_or, not_lt] at hn
  linarith [hn.1, hn.2]

end ATK.HausdorffVariation

namespace ATK.EnergiaNegativa

open Finset

/-- Diferença iterada: `B a n 0 = a n`, `B a n (k+1) = B a n k - B a (n+1) k`. -/
def B (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | n, 0 => a n
  | n, k+1 => B a n k - B a (n+1) k

theorem B_zero (a : ℕ → ℝ) (n : ℕ) : B a n 0 = a n := rfl

theorem B_succ (a : ℕ → ℝ) (n k : ℕ) : B a n (k+1) = B a n k - B a (n+1) k := rfl

/-- Forma fechada: `B a n k = Σ_{i=0}^{k} (-1)^i C(k,i) a (n+i)`. -/
theorem B_eq_sum (a : ℕ → ℝ) (k : ℕ) : ∀ n,
    B a n k = ∑ i ∈ range (k+1), (-1:ℝ)^i * (k.choose i : ℝ) * a (n+i) := by
  induction k with
  | zero => intro n; simp [B]
  | succ k ih =>
    intro n
    rw [B_succ, ih n, ih (n+1)]
    have hS : ∑ i ∈ range (k+1), (-1:ℝ)^i * (k.choose i : ℝ) * a (n+i)
        = ∑ x ∈ range (k+1), (-1:ℝ)^x * (-1) * (k.choose (x+1) : ℝ) * a (n+(x+1)) + a n := by
      rw [sum_range_succ' _ k,
        sum_range_succ (fun x => (-1:ℝ)^x * (-1) * (k.choose (x+1) : ℝ) * a (n+(x+1))) k]
      simp [Nat.choose_succ_self, pow_succ]
    have hT : ∑ i ∈ range (k+1), (-1:ℝ)^i * (k.choose i : ℝ) * a (n+1+i)
        = - ∑ x ∈ range (k+1), (-1:ℝ)^x * (-1) * (k.choose x : ℝ) * a (n+(x+1)) := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro x _
      rw [show n+1+x = n+(x+1) by ring]; ring
    have hU : ∑ i ∈ range (k+1+1), (-1:ℝ)^i * ((k+1).choose i : ℝ) * a (n+i)
        = ∑ x ∈ range (k+1), (-1:ℝ)^x * (-1) * (k.choose x : ℝ) * a (n+(x+1))
          + (∑ x ∈ range (k+1), (-1:ℝ)^x * (-1) * (k.choose (x+1) : ℝ) * a (n+(x+1)) + a n) := by
      rw [sum_range_succ' _ (k+1)]
      simp only [Nat.choose_succ_succ', Nat.cast_add, pow_succ, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul, add_zero, mul_add, add_mul, sum_add_distrib]
      ring
    rw [hU, ← hS, hT]
    ring

/-- `W a N j = C(N,j) · B a j (N-j)`. -/
def W (a : ℕ → ℝ) (N j : ℕ) : ℝ := (N.choose j : ℝ) * B a j (N - j)

/-- Reagrupamento: os pesos `(N+1-j)/(N+1)` e `(j+1)/(N+1)` somam 1 em cada índice. -/
theorem regroup (N : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (N+1), (((N:ℝ)+1-j)/((N:ℝ)+1) * f j + ((j:ℝ)+1)/((N:ℝ)+1) * f (j+1))
      = ∑ k ∈ range (N+2), f k := by
  have hN : ((N:ℝ)+1) ≠ 0 := by positivity
  rw [sum_add_distrib]
  have e1 : ∑ j ∈ range (N+1), ((N:ℝ)+1-j)/((N:ℝ)+1) * f j
      = ∑ k ∈ range (N+2), ((N:ℝ)+1-k)/((N:ℝ)+1) * f k := by
    rw [sum_range_succ _ (N+1)]; push_cast; simp
  have e2 : ∑ j ∈ range (N+1), ((j:ℝ)+1)/((N:ℝ)+1) * f (j+1)
      = ∑ k ∈ range (N+2), (k:ℝ)/((N:ℝ)+1) * f k := by
    rw [sum_range_succ' _ (N+1)]; push_cast; simp
  rw [e1, e2, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  field_simp
  ring

/-- Recorrência entre níveis. -/
theorem W_rec (a : ℕ → ℝ) {N j : ℕ} (hj : j ≤ N) :
    W a N j = ((N:ℝ)+1-j)/((N:ℝ)+1) * W a (N+1) j
      + ((j:ℝ)+1)/((N:ℝ)+1) * W a (N+1) (j+1) := by
  have hN : ((N:ℝ)+1) ≠ 0 := by positivity
  have hk : N + 1 - j = (N - j) + 1 := by omega
  have hk' : N + 1 - (j+1) = N - j := by omega
  unfold W
  rw [hk, hk', B_succ]
  have c1 : ((N+1).choose j : ℝ) * ((N:ℝ)+1-j) = (N.choose j : ℝ) * ((N:ℝ)+1) := by
    have := Nat.choose_mul_succ_eq N j
    have h2 : ((N + 1 - j : ℕ) : ℝ) = (N:ℝ)+1-j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h2]; exact_mod_cast this.symm
  have c2 : ((N+1).choose (j+1) : ℝ) * ((j:ℝ)+1) = (N.choose j : ℝ) * ((N:ℝ)+1) := by
    have := Nat.add_one_mul_choose_eq N j
    have h3 : ((N+1).choose (j+1)) * (j+1) = N.choose j * (N+1) := by rw [← this, mul_comm]
    exact_mod_cast h3
  field_simp
  linear_combination (-(B a j (N - j) - B a (j+1) (N-j))) * c1 + (-B a (j+1) (N-j)) * c2

theorem sum_W (a : ℕ → ℝ) (N : ℕ) : ∑ j ∈ range (N+1), W a N j = a 0 := by
  induction N with
  | zero => simp [W, B]
  | succ N ih =>
    rw [← ih, ← regroup N (W a (N+1))]
    apply sum_congr rfl
    intro j hj
    exact (W_rec a (Nat.lt_succ_iff.mp (mem_range.mp hj))).symm

/-- Energia negativa. -/
def E (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ j ∈ range (N+1), max 0 (-W a N j)

/-- Variação total. -/
def V (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ j ∈ range (N+1), |W a N j|

theorem E_nonneg (a : ℕ → ℝ) (N : ℕ) : 0 ≤ E a N :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem two_E (a : ℕ → ℝ) (N : ℕ) : 2 * E a N = V a N - a 0 := by
  have h : ∀ x : ℝ, |x| = x + 2 * max 0 (-x) := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos hx, max_eq_right (by linarith)]; ring
  unfold V E
  simp only [h, sum_add_distrib, ← Finset.mul_sum, sum_W]
  ring

theorem V_mono_step (a : ℕ → ℝ) (N : ℕ) : V a N ≤ V a (N+1) := by
  unfold V
  rw [← regroup N (fun k => |W a (N+1) k|)]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [W_rec a hj']
  apply ATK.HausdorffVariation.local_contraction
  · apply div_nonneg _ (by positivity)
    have : (j:ℝ) ≤ N := by exact_mod_cast hj'
    linarith
  · positivity

theorem E_mono_step (a : ℕ → ℝ) (N : ℕ) : E a N ≤ E a (N+1) := by
  have h1 := two_E a N
  have h2 := two_E a (N+1)
  have h3 := V_mono_step a N
  linarith

theorem E_monotone (a : ℕ → ℝ) : Monotone (E a) :=
  monotone_nat_of_le_succ (E_mono_step a)

/-- `ℰ_N < ε` frequentemente para todo `ε > 0` (isto é, liminf ℰ_N = 0) força `ℰ_N = 0`
para todo `N`. Enunciado com `∃ᶠ`: `Filter.liminf` em `ℝ` dá 0 por convenção para
sequências não limitadas, e por isso não serve aqui. -/
theorem E_zero_of_frequently (a : ℕ → ℝ)
    (h : ∀ ε > 0, ∃ᶠ N in Filter.atTop, E a N < ε) : ∀ N, E a N = 0 := by
  intro N
  by_contra hne
  have hpos : 0 < E a N := lt_of_le_of_ne (E_nonneg a N) (Ne.symm hne)
  obtain ⟨M, hM, hlt⟩ := (Filter.frequently_atTop.mp (h _ hpos)) N
  exact absurd (E_monotone a hM) (not_le.mpr hlt)

/-- Se a energia some em todos os níveis, todos os `W a N j` são não negativos. -/
theorem W_nonneg_of_E_zero (a : ℕ → ℝ) (h : ∀ N, E a N = 0) (N j : ℕ) (hj : j ≤ N) :
    0 ≤ W a N j := by
  have hs := h N
  unfold E at hs
  have := (sum_eq_zero_iff_of_nonneg (fun i _ => le_max_left 0 (-W a N i))).mp hs j
    (mem_range.mpr (Nat.lt_succ_of_le hj))
  have : -W a N j ≤ 0 := by rw [← this]; exact le_max_right _ _
  linarith

/-! Forma do enunciado colado: `m` momentos, `R` escala, `a n = m n / R ^ n`. -/

/-- `W_{N,j}(m,R) = C(N,j) Σ_i (-1)^i C(N-j,i) m_{j+i}/R^{j+i}`. -/
noncomputable def Wm (m : ℕ → ℝ) (R : ℝ) (N j : ℕ) : ℝ := W (fun n => m n / R ^ n) N j

noncomputable def Em (m : ℕ → ℝ) (R : ℝ) (N : ℕ) : ℝ := E (fun n => m n / R ^ n) N

theorem Wm_eq (m : ℕ → ℝ) (R : ℝ) (N j : ℕ) :
    Wm m R N j = (N.choose j : ℝ) *
      ∑ i ∈ range (N - j + 1), (-1:ℝ)^i * ((N-j).choose i : ℝ) * (m (j+i) / R ^ (j+i)) := by
  unfold Wm W; rw [B_eq_sum]

theorem sum_Wm (m : ℕ → ℝ) (R : ℝ) (N : ℕ) : ∑ j ∈ range (N+1), Wm m R N j = m 0 := by
  unfold Wm; rw [sum_W]; simp

theorem two_Em (m : ℕ → ℝ) (R : ℝ) (N : ℕ) :
    2 * Em m R N = ∑ j ∈ range (N+1), |Wm m R N j| - m 0 := by
  unfold Em Wm; rw [two_E]; unfold V; simp

theorem Em_mono (m : ℕ → ℝ) (R : ℝ) : Monotone (Em m R) := E_monotone _

theorem Em_zero_of_frequently (m : ℕ → ℝ) (R : ℝ)
    (h : ∀ ε > 0, ∃ᶠ N in Filter.atTop, Em m R N < ε) : ∀ N, Em m R N = 0 :=
  E_zero_of_frequently _ h

end ATK.EnergiaNegativa
