import ATK.BSDLocalFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ATK.BSDLocalFactors

theorem goodCoeff_neg (p : ℕ) (a : ℤ) (n : ℕ) :
    goodCoeff p (-a) n = (-1 : ℤ)^n * goodCoeff p a n := by
  have pair (k : ℕ) :
      goodCoeff p (-a) k = (-1 : ℤ)^k * goodCoeff p a k ∧
      goodCoeff p (-a) (k+1) = (-1 : ℤ)^(k+1) * goodCoeff p a (k+1) := by
    induction k with
    | zero => simp [goodCoeff]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change (-a) * goodCoeff p (-a) (k+1) - (p:ℤ)*goodCoeff p (-a) k =
        (-1:ℤ)^(k+2) * (a*goodCoeff p a (k+1)-(p:ℤ)*goodCoeff p a k)
      rw [ih.1, ih.2, pow_succ (-1:ℤ) (k+1), pow_succ (-1:ℤ) k]
      ring
  exact (pair n).1

theorem goodCoeff_pos_pair {p : ℕ} {a : ℤ} (ha : 0 ≤ a) (hd : 4*(p:ℤ) ≤ a^2) (k : ℕ) :
    0 ≤ goodCoeff p a k ∧ 0 ≤ goodCoeff p a (k+1) ∧
      a * goodCoeff p a k ≤ 2 * goodCoeff p a (k+1) := by
  induction k with
  | zero => simp [goodCoeff, ha]; omega
  | succ k ih =>
    rcases ih with ⟨h0,h1,hr⟩
    have h2 := mul_le_mul_of_nonneg_right hd h0
    have h3 := mul_le_mul_of_nonneg_left hr ha
    have h4 : 2*(p:ℤ)*goodCoeff p a k ≤ a*goodCoeff p a (k+1) := by
      nlinarith
    have h5 := mul_nonneg ha h1
    refine ⟨h1, ?_, ?_⟩
    · change 0 ≤ a*goodCoeff p a (k+1) - (p:ℤ)*goodCoeff p a k
      nlinarith
    · change a*goodCoeff p a (k+1) ≤ 2*(a*goodCoeff p a (k+1) - (p:ℤ)*goodCoeff p a k)
      nlinarith

theorem goodCoeff_real_root_bound {p : ℕ} {a : ℤ} (ha : 0 ≤ a) (hap : a ≤ (p:ℤ))
    (hd : 4*(p:ℤ) ≤ a^2) (n : ℕ) : goodCoeff p a n ≤ (p:ℤ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [goodCoeff]
    | 1 => simpa [goodCoeff] using hap
    | k+2 =>
      have h0 := (goodCoeff_pos_pair ha hd k).1
      have h1 := (goodCoeff_pos_pair ha hd k).2.1
      have hp : 0 ≤ (p:ℤ) := by positivity
      calc goodCoeff p a (k+2)
          ≤ a * goodCoeff p a (k+1) := by
            change a * goodCoeff p a (k+1) - (p:ℤ)*goodCoeff p a k ≤ _
            exact sub_le_self _ (mul_nonneg hp h0)
        _ ≤ (p:ℤ)*goodCoeff p a (k+1) := mul_le_mul_of_nonneg_right hap h1
        _ ≤ (p:ℤ)*(p:ℤ)^(k+1) := mul_le_mul_of_nonneg_left (ih (k+1) (by omega)) hp
        _ = (p:ℤ)^(k+2) := (pow_succ' (p:ℤ) (k+1)).symm

-- Discriminant energy identity, valid for all traces and all k.
theorem goodCoeff_energy (p : ℕ) (a : ℤ) (k : ℕ) :
    (2*goodCoeff p a (k+1)-a*goodCoeff p a k)^2 +
      (4*(p:ℤ)-a^2)*(goodCoeff p a k)^2 = 4*(p:ℤ)^(k+1) := by
  induction k with
  | zero => simp [goodCoeff]; ring
  | succ k ih =>
    change (2*(a*goodCoeff p a (k+1)-(p:ℤ)*goodCoeff p a k)-a*goodCoeff p a (k+1))^2 +
      (4*(p:ℤ)-a^2)*(goodCoeff p a (k+1))^2 = 4*(p:ℤ)^(k+2)
    rw [pow_succ]
    calc _ = (p:ℤ)*((2*goodCoeff p a (k+1)-a*goodCoeff p a k)^2 +
        (4*(p:ℤ)-a^2)*(goodCoeff p a k)^2) := by ring
      _ = _ := by rw [ih]; ring

theorem goodCoeff_square_bound {p : ℕ} {a : ℤ} (hp : 2 ≤ p) (hd : a^2 < 4*(p:ℤ))
    {n : ℕ} (hn : 3 ≤ n) : (goodCoeff p a n)^2 ≤ ((p:ℤ)^n)^2 := by
  have hd1 : 1 ≤ 4*(p:ℤ)-a^2 := by omega
  have he := goodCoeff_energy p a n
  have hmul := mul_le_mul_of_nonneg_right hd1 (sq_nonneg (goodCoeff p a n))
  have he1 : (goodCoeff p a n)^2 ≤ 4*(p:ℤ)^(n+1) := by
    nlinarith [sq_nonneg (2*goodCoeff p a (n+1)-a*goodCoeff p a n)]
  have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp
  have hp4 : 4 ≤ (p:ℤ)^2 := by nlinarith
  calc _ ≤ 4*(p:ℤ)^(n+1) := he1
    _ ≤ (p:ℤ)^2*(p:ℤ)^(n+1) :=
      mul_le_mul_of_nonneg_right hp4 (by positivity)
    _ = (p:ℤ)^(n+3) := by rw [← pow_add]; congr 1; omega
    _ ≤ (p:ℤ)^(n*2) := pow_le_pow_right₀ (by omega) (by omega)
    _ = _ := by rw [pow_mul]

theorem goodCoeff_sharp_nonneg {p : ℕ} {a : ℤ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hap : a ≤ (p:ℤ))
    (n : ℕ) : (goodCoeff p a n).natAbs ≤ p^n := by
  have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℤ) ≤ p := by omega
  have hpow : 0 ≤ (p:ℤ)^n := by positivity
  have hbounds : -((p:ℤ)^n) ≤ goodCoeff p a n ∧ goodCoeff p a n ≤ (p:ℤ)^n := by
    by_cases hd : 4*(p:ℤ) ≤ a^2
    · exact ⟨(neg_nonpos.mpr hpow).trans (goodCoeff_pos_pair ha hd n).1,
        goodCoeff_real_root_bound ha hap hd n⟩
    · have hd' : a^2 < 4*(p:ℤ) := lt_of_not_ge hd
      match n with
      | 0 => simp [goodCoeff]
      | 1 => simpa [goodCoeff] using And.intro (by omega : -(p:ℤ) ≤ a) hap
      | 2 =>
        simp only [goodCoeff, mul_one]
        have hsq := mul_le_mul hap hap ha hp0
        constructor <;> nlinarith [sq_nonneg a]
      | k+3 =>
        have hs := goodCoeff_square_bound hp hd' (show 3 ≤ k+3 by omega)
        have hh : 0 ≤ (p:ℤ)^(k+3) := by positivity
        constructor <;> nlinarith
  have e : (p:ℤ)^n = ((p^n : ℕ):ℤ) := by norm_cast
  rw [e] at hbounds
  omega

theorem goodCoeff_sharp {p : ℕ} {a : ℤ} (hp : 2 ≤ p) (ha : a.natAbs ≤ p)
    (n : ℕ) : (goodCoeff p a n).natAbs ≤ p^n := by
  by_cases h : 0 ≤ a
  · apply goodCoeff_sharp_nonneg hp h
    omega
  · have hna : 0 ≤ -a := by omega
    have hnap : -a ≤ (p:ℤ) := by omega
    have hn := goodCoeff_sharp_nonneg hp hna hnap n
    rw [goodCoeff_neg, Int.natAbs_mul, Int.natAbs_pow] at hn
    simpa using hn

end ATK.BSDLocalFactors
#print axioms ATK.BSDLocalFactors.goodCoeff_sharp
