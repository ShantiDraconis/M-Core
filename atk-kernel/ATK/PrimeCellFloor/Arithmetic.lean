import ATK.PrimeCellFloor.CellBounds
import Mathlib.NumberTheory.Bertrand
open Finset
namespace ATK.PrimeCellFloor
open ATK.Conditional.Riemann (DN residualSq)
open ATK.GramBaezDuarte (S)
theorem A_one {N : ℕ} (c : Fin (N+1) → ℝ) :
    A c 1 = 1 + c 0 - S c := by
  unfold A S
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.zero_add,Nat.mod_one,Nat.cast_zero, mul_zero,zero_div,
    zero_add,div_one,Nat.cast_one]
  have he : (∑ k : Fin N, c k.succ * ((1 % (k.succ.val+1) : ℕ) : ℝ) / ((k.succ.val:ℝ)+1)) =
      ∑ k : Fin N, c k.succ / ((k.succ.val:ℝ)+1) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.mod_eq_of_lt (by simp only [Fin.val_succ]; omega : 1 < k.succ.val+1), Nat.cast_one,mul_one]
  rw [he]
  ring

theorem mod_pred_no_dvd {p k : ℕ} (hp : 0 < p) (hk : 1 < k) (hnd : ¬ k ∣ p) :
    p % k = (p-1)%k+1 := by
  have e := Nat.add_mod (p-1) 1 k
  rw [show p-1+1=p by omega, Nat.mod_eq_of_lt hk] at e
  have hh : (p-1)%k < k := Nat.mod_lt _ (by omega)
  have hne : p % k ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hsmall : (p-1)%k+1<k := by
    by_contra! hn
    rw [show (p-1)%k+1=k by omega, Nat.mod_self] at e
    exact hne e
  rwa [Nat.mod_eq_of_lt hsmall] at e

theorem A_prime_jump {N p : ℕ} (c : Fin (N+1) → ℝ) (hp : p.Prime)
    (hlarge : N+1 < p) : A c p - (A c (p-1) - S c) = c 0 := by
  unfold A S
  simp only [Fin.sum_univ_succ, Fin.val_zero, Nat.zero_add, Nat.mod_one,
    Nat.cast_zero,mul_zero,zero_div,div_one,zero_add]
  have he : (∑ k : Fin N, c k.succ * ((p % (k.succ.val+1):ℕ):ℝ) / ((k.succ.val:ℝ)+1)) =
      (∑ k : Fin N, c k.succ * (((p-1) % (k.succ.val+1):ℕ):ℝ) / ((k.succ.val:ℝ)+1)) +
      ∑ k : Fin N, c k.succ / ((k.succ.val:ℝ)+1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : 1 < k.succ.val+1 := by simp only [Fin.val_succ]; omega
    have hkn : k.succ.val+1 ≤ N+1 := k.succ.isLt
    have hnd : ¬ k.succ.val+1 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with heq|heq <;> omega
    rw [mod_pred_no_dvd hp.pos hk' hnd, Nat.cast_add, Nat.cast_one]
    ring
  rw [he]
  ring

theorem residual_floor_prime {N p : ℕ} (c : Fin (N+1) → ℝ) (hp : p.Prime)
    (hlarge : N+1 < p) :
    1 ≤ 99*((p:ℝ)+1)^2 * residualSq (N+1) c := by
  let D := residualSq (N+1) c
  have hD : 0 ≤ D := (ATK.RelacionalDN.residualSq_pos _ _).le
  have hS : S c ^ 2 ≤ D := ATK.BaezDuarteBridge.tailS_sq_le c
  have hA := (cell_lower c 1 (by decide)).1
  norm_num at hA
  change A c 1 ^ 2 ≤ 16*D at hA
  have hAp := (cell_lower c p hp.pos).1
  have hAm := (cell_lower c (p-1) (by have := hp.two_le; omega)).2
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have e : ((p-1:ℕ):ℝ)+1 = p := by rw [Nat.cast_sub hp.pos]; ring
  rw [e] at hAm
  have hAm' : (A c (p-1)-S c)^2 ≤ 4*((p:ℝ)+1)^2*D := by
    apply hAm.trans
    exact mul_le_mul_of_nonneg_right (by nlinarith) hD
  have heq := A_prime_jump c hp hlarge
  have hc0 : c 0 ^2 ≤ 16*((p:ℝ)+1)^2*D := by
    rw [← heq]
    nlinarith [sq_nonneg (A c p + (A c (p-1)-S c))]
  have h1 := A_one c
  have hcomb : 1 ≤ 3*(A c 1 ^2 + S c ^2 + c 0 ^2) := by
    nlinarith [sq_nonneg (A c 1 - S c), sq_nonneg (A c 1 + c 0), sq_nonneg (S c + c 0)]
  have hP : 1 ≤ ((p:ℝ)+1)^2 := by nlinarith
  have hD' := mul_le_mul_of_nonneg_right hP hD
  nlinarith
theorem DN_polynomial_floor (N : ℕ) :
    1 ≤ 891*((N:ℝ)+1)^2 * DN (N+1) := by
  obtain ⟨p,hp,hpgt,hple⟩ := Nat.exists_prime_lt_and_le_two_mul (N+1) (by omega)
  rw [ATK.GramBaezDuarte.DN_attained]
  let c := (ATK.GramBaezDuarte.G (N+1))⁻¹.mulVec (ATK.GramBaezDuarte.b (N+1))
  change 1 ≤ 891*((N:ℝ)+1)^2 * residualSq (N+1) c
  have h := residual_floor_prime c hp hpgt
  have hD := (ATK.RelacionalDN.residualSq_pos (N+1) c).le
  have hpr : (p:ℝ) ≤ 2*((N:ℝ)+1) := by exact_mod_cast hple
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hle : 99*((p:ℝ)+1)^2 ≤ 891*((N:ℝ)+1)^2 := by
    have hh : (p:ℝ)+1 ≤ 3*((N:ℝ)+1) := by linarith
    have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (p:ℝ)+1) hh 2
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right hle hD)
#print axioms A_one
#print axioms A_prime_jump
#print axioms residual_floor_prime
#print axioms DN_polynomial_floor
end ATK.PrimeCellFloor
