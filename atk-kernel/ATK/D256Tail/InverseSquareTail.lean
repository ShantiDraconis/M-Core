import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Finset
namespace ATK.D256Tail

noncomputable def invPartial (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, ((j:ℝ)+1)*(-x)^j

theorem partial_identity (m : ℕ) (x : ℝ) :
    (1+x)^2 * invPartial m x = 1 - (-x)^m*((m:ℝ)+1+(m:ℝ)*x) := by
  induction m with
  | zero => simp [invPartial]
  | succ m ih =>
    simp only [invPartial, Finset.sum_range_succ, Nat.cast_succ, pow_succ] at *
    rw [mul_add,ih]
    ring

theorem inverse_square_remainder (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |1/(1+x)^2 - invPartial m x| ≤ ((m:ℝ)+1)*x^m := by
  have hpos : 0 < 1+x := by linarith
  have hiden := partial_identity m x
  have he : 1/(1+x)^2 - invPartial m x =
      (-x)^m * (((m:ℝ)+1+(m:ℝ)*x)/(1+x)^2) := by
    field_simp
    nlinarith
  rw [he, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx]
  have hM : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hnum : 0 ≤ (m:ℝ)+1+(m:ℝ)*x := by positivity
  rw [abs_of_nonneg (div_nonneg hnum (sq_nonneg _)),mul_comm ((m:ℝ)+1)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx _)
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
  have h1 : 0 ≤ (m:ℝ)*x^2 := mul_nonneg hM (sq_nonneg x)
  have h2 : 0 ≤ (m:ℝ)*x := mul_nonneg hM hx
  nlinarith [sq_nonneg x]

theorem scaled_remainder (m : ℕ) {n u : ℝ} (hn : 0 < n) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |1/(n+u)^2 - invPartial m (u/n)/n^2| ≤ ((m:ℝ)+1)/n^(m+2) := by
  have hq : 0 ≤ u/n := div_nonneg hu hn.le
  have hp : 0 < 1+u/n := by linarith
  have hp2 : 0 < n+u := by linarith
  have he : 1/(n+u)^2 - invPartial m (u/n)/n^2 =
      (1/(1+u/n)^2 - invPartial m (u/n))/n^2 := by
    field_simp
    <;> ring
  rw [he,abs_div,abs_of_nonneg (sq_nonneg n)]
  calc
    _ ≤ (((m:ℝ)+1)*(u/n)^m)/n^2 := div_le_div_of_nonneg_right (inverse_square_remainder m hq) (sq_nonneg n)
    _ = ((m:ℝ)+1)*u^m/n^(m+2) := by rw [div_pow,pow_add]; ring
    _ ≤ ((m:ℝ)+1)/n^(m+2) := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hn.le _)
      have hm : u^m ≤ 1 := by simpa using pow_le_pow_left₀ hu hu1 m
      nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (m:ℝ)+1)]

theorem telescoping_reciprocals (J : ℕ) :
    (∑ j ∈ Finset.range J, (1:ℝ)/(((j:ℝ)+2)*((j:ℝ)+1))) = 1 - 1/((J:ℝ)+1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    have h1 : ((J:ℝ)+1) ≠ 0 := by positivity
    have h2 : ((J:ℝ)+2) ≠ 0 := by positivity
    field_simp
    <;> ring

theorem finite_tail_error (m J : ℕ) :
    (∑ j ∈ Finset.range J, ((m:ℝ)+1)/(((j:ℝ)+2)^(m+2))) ≤ ((m:ℝ)+1)/2^m := by
  have hpoint : ∀ j : ℕ, ((m:ℝ)+1)/(((j:ℝ)+2)^(m+2)) ≤
      (((m:ℝ)+1)/2^m)*(1/(((j:ℝ)+2)*((j:ℝ)+1))) := by
    intro j
    let n : ℝ := (j:ℝ)+2
    have hn : 2 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hn0 : 0 < n := by linarith
    have hp : (2:ℝ)^m ≤ n^m := pow_le_pow_left₀ (by norm_num) hn _
    have hnm : 0 < n-1 := by linarith
    have hl : 0 ≤ n*(n-1) := mul_nonneg hn0.le hnm.le
    have hsq : n*(n-1) ≤ n^2 := by nlinarith
    have hmul : (2:ℝ)^m * (n*(n-1)) ≤ n^m*n^2 :=
      mul_le_mul hp hsq hl (pow_nonneg hn0.le _)
    have hden : 0 < (2:ℝ)^m*(n*(n-1)) := mul_pos (by positivity) (mul_pos hn0 hnm)
    have hpden : 0 < n^(m+2) := by positivity
    have h': ((m:ℝ)+1)/n^(m+2) ≤ ((m:ℝ)+1)/((2:ℝ)^m*(n*(n-1))) := by
      apply div_le_div_of_nonneg_left (by positivity) hden
      rwa [pow_add]
    have he : (j:ℝ)+1 = n-1 := by dsimp [n]; ring
    rw [he]
    change ((m:ℝ)+1)/n^(m+2) ≤ _
    refine h'.trans_eq ?_
    change ((m:ℝ)+1)/((2:ℝ)^m*(n*(n-1))) = (((m:ℝ)+1)/2^m)*(1/(n*(n-1)))
    field_simp
  calc
    _ ≤ ∑ j ∈ Finset.range J, (((m:ℝ)+1)/2^m)*(1/(((j:ℝ)+2)*((j:ℝ)+1))) :=
      Finset.sum_le_sum fun j _ => hpoint j
    _ = (((m:ℝ)+1)/2^m)*(1-1/((J:ℝ)+1)) := by rw [← Finset.mul_sum,telescoping_reciprocals]
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity : 0 ≤ (1:ℝ)/((J:ℝ)+1)))
        (by positivity : 0 ≤ ((m:ℝ)+1)/2^m)

theorem sixty_term_error (J : ℕ) :
    (∑ j ∈ Finset.range J, (61:ℝ)/(((j:ℝ)+2)^62)) ≤ (1:ℝ)/10^16 := by
  have h := finite_tail_error 60 J
  norm_num at h
  exact h.trans (by norm_num)

#print axioms partial_identity
#print axioms inverse_square_remainder
#print axioms scaled_remainder
#print axioms finite_tail_error
#print axioms sixty_term_error
end ATK.D256Tail
