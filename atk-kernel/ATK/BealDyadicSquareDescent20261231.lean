import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Tactic
namespace ATK.BealDyadicSquareDescent

/-- An odd primitive difference of two squares that is a power of two
has an exactly determined large square root; no residue is discarded. -/
theorem odd_square_difference_dyadic_root {A C k : ℕ}
    (hA : A%2=1) (hC : C%2=1) (he : A^2+2^k=C^2) :
    C=2^(k-2)+1 := by
  have hCA : A<C := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 2
    have hpos : 0<(2:ℕ)^k := by positivity
    omega
  have hpos : 0 < (2:ℕ)^k := by positivity
  have hf : (C+A)*(C-A)=2^k := by rw [←sq_tsub_sq]; omega
  have hD : C-A ∣ 2^k := ⟨C+A,by rw [←hf,mul_comm]⟩
  have hE : C+A ∣ 2^k := ⟨C-A,hf.symm⟩
  obtain ⟨i,hi,hDi⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hD
  obtain ⟨j,hj,hEj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hE
  have hij : i<j := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
    rw [←hDi,←hEj] at hle
    omega
  have hi1 : i=1 := by
    have hi0 : i≠0 := by
      intro h
      rw [h,pow_zero] at hDi
      omega
    by_contra! h
    have h2i : 2 ≤ i := by omega
    have hd4 : 4∣C-A := by rw [hDi]; exact pow_dvd_pow 2 h2i
    have he4 : 4∣C+A := by rw [hEj]; exact pow_dvd_pow 2 (show 2 ≤ j by omega)
    have hdiff := Nat.dvd_sub he4 hd4
    have hdiffeq : C+A-(C-A)=2*A := by omega
    rw [hdiffeq] at hdiff
    obtain ⟨m,hm⟩ := hdiff
    omega
  rw [hi1] at hDi
  norm_num at hDi
  rw [hDi,hEj,←pow_succ] at hf
  have hjk : j+1=k := Nat.pow_right_injective (by decide : 2≤(2:ℕ)) hf
  have hjs : j=(k-2)+1 := by omega
  rw [hjs,pow_succ] at hEj
  omega

#print axioms odd_square_difference_dyadic_root
end ATK.BealDyadicSquareDescent
