import ATK.BealCoprimeExponentPrecisionMinimal20261231
import ATK.BealOddPrimeFactor20261231

namespace ATK.BealUnitEvenOutput
open ATK.BealFermatDescent ATK.BealOddPrimeFactor

/-- Even the two-unit gap between positive powers is strictly larger
than two, for every exponent at least two. -/
theorem power_gap_gt_two {r n : ℕ} (hr : 0<r) (hn : 2≤n) :
    r^n+2 < (r+1)^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => norm_num [pow_two]; nlinarith
  | succ k ih =>
    rw [show 2+(k+1)=2+k+1 by omega,pow_succ,pow_succ]
    have h₁ : r^(2+k)+3 ≤ (r+1)^(2+k) := by omega
    have h₂ := Nat.mul_le_mul_right (r+1) h₁
    nlinarith [pow_pos hr (2+k)]

/-- Exact natural factorization of a square one above a positive power. -/
theorem unit_square_factors {b C y : ℕ} (hb : 0<b)
    (h : 1+b^y=C^2) :
    1<C ∧ (C-1)*(C+1)=b^y := by
  have hp := pow_pos hb y
  have hC : 1<C := by
    by_contra! hn
    have hh := Nat.pow_le_pow_left hn 2
    omega
  have hh : C-1+1=C := by omega
  refine ⟨hC,?_⟩
  nlinarith [h,hh,congrArg (fun n : ℕ => n*n) hh]

/-- Genuine infinite exclusion: one summand is one, the other is an odd
positive power, and the output is a square. No external Diophantine theorem. -/
theorem unit_odd_square_excluded {b C y : ℕ} (hb : 0<b)
    (hodd : Odd b) (hy : 2≤y) : 1+b^y ≠ C^2 := by
  intro h
  obtain ⟨hC,hfac⟩ := unit_square_factors hb h
  let d := C-1
  let e := C+1
  change d*e=b^y at hfac
  have hd : 0<d := by dsimp [d]; omega
  have he : 0<e := by dsimp [e]; omega
  have hdiff : e=d+2 := by dsimp [e,d]; omega
  have hcop : d.Coprime e := by
    apply Nat.coprime_of_dvd
    intro l hl hld hle
    have hl2 : l∣2 := by
      have hh := Nat.dvd_sub hle hld
      rwa [hdiff,Nat.add_sub_cancel_left] at hh
    have hl' : l=2 := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hl2).resolve_left hl.ne_one
    have hlb : l∣b := hl.dvd_of_dvd_pow (by rw [←hfac]; exact dvd_mul_of_dvd_left hld _)
    subst l
    exact hodd.not_two_dvd_nat hlb
  obtain ⟨s,hs⟩ := coprime_power_factor (by omega : y≠0) hd.ne' he.ne' hcop hfac
  obtain ⟨r,hr⟩ := coprime_power_factor (by omega : y≠0) he.ne' hd.ne' hcop.symm
    (by rw [mul_comm]; exact hfac)
  have hrp : 0<r := by
    by_contra! hn
    have hz : r=0 := by omega
    rw [hr,hz,zero_pow (by omega : y≠0)] at hd
    omega
  have hrs : r<s := by
    by_contra! hn
    have hle := Nat.pow_le_pow_left hn y
    rw [←hr,←hs] at hle
    omega
  have hgap := power_gap_gt_two hrp hy
  have hle := Nat.pow_le_pow_left (show r+1 ≤ s by omega) y
  rw [←hr,←hs] at *
  omega

/-- If the other base has only one prime in its support, a square output
would force its square root to be at most three. -/
theorem unit_prime_power_square_root_le_three {p k C y : ℕ}
    (hp : p.Prime) (h : 1+(p^k)^y=C^2) : C≤3 := by
  obtain ⟨hC,hfac⟩ := unit_square_factors (pow_pos hp.pos k) h
  rw [←pow_mul] at hfac
  have hd : 0<C-1 := by omega
  have he : 0<C+1 := by omega
  have hD : C-1 ∣ p^(k*y) := ⟨C+1,hfac.symm⟩
  have hE : C+1 ∣ p^(k*y) := ⟨C-1,by rw [mul_comm (C+1) (C-1)]; exact hfac.symm⟩
  obtain ⟨i,hi,hdi⟩ := (Nat.dvd_prime_pow hp).mp hD
  obtain ⟨j,hj,hej⟩ := (Nat.dvd_prime_pow hp).mp hE
  have hdde : C-1∣C+1 := by
    rcases le_total i j with hij|hji
    · rw [hdi,hej]; exact pow_dvd_pow p hij
    · have hrev : C+1∣C-1 := by rw [hdi,hej]; exact pow_dvd_pow p hji
      have hle := Nat.le_of_dvd hd hrev
      omega
  have hd2 : C-1∣2 := by
    have hh := Nat.dvd_sub hdde (dvd_refl (C-1))
    have hdiff : C+1-(C-1)=2 := by omega
    rwa [hdiff] at hh
  have := Nat.le_of_dvd (by decide : 0<2) hd2
  omega

/-- Whole even-output signature with one unit summand and a prime-power
opposite base is impossible as soon as the original output exponent exceeds two. -/
theorem unit_prime_power_even_output_excluded {p k c y z : ℕ}
    (hp : p.Prime) (hz : 2<z) (hze : 2∣z) :
    1+(p^k)^y ≠ c^z := by
  obtain ⟨t,ht⟩ := hze
  intro he
  have h : 1+(p^k)^y=(c^t)^2 := by
    calc 1+(p^k)^y = c^z := he
      _ = (c^t)^2 := by rw [ht, ←pow_mul, mul_comm t 2]
  have hc : 1<c := by
    by_contra! hn
    have hle := Nat.pow_le_pow_left hn z
    have hp' := pow_pos (pow_pos hp.pos k) y
    simp only [one_pow] at hle
    omega
  have ht2 : 2≤t := by omega
  have hl : 4≤c^t := by
    calc 4 = (2:ℕ)^2 := by decide
      _ ≤ c^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ c^t := pow_le_pow_right₀ (by omega) ht2
  have hle := unit_prime_power_square_root_le_three hp h
  omega

/-- All even-output multiples are excluded when the opposite base is odd,
independently of its prime support. -/
theorem unit_odd_even_output_excluded {b c y z : ℕ}
    (hb : 0<b) (hodd : Odd b) (hy : 2≤y) (hze : 2∣z) :
    1+b^y ≠ c^z := by
  obtain ⟨t,rfl⟩ := hze
  intro he
  exact unit_odd_square_excluded (C:=c^t) hb hodd hy (by rw [←pow_mul,mul_comm t 2]; exact he)

#print axioms power_gap_gt_two
#print axioms unit_square_factors
#print axioms unit_odd_square_excluded
#print axioms unit_prime_power_square_root_le_three
#print axioms unit_prime_power_even_output_excluded
#print axioms unit_odd_even_output_excluded
end ATK.BealUnitEvenOutput
