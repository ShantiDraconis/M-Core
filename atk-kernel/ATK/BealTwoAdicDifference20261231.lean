import ATK.BealPrimePowerResidual20261231

namespace ATK.BealTwoAdicDifference
open ATK.BealReduction ATK.BealFermatDescent ATK.BealPrimePowerChannel

private theorem square_mod_four (n : ℕ) : n^2%4=n%2 := by
  rw [Nat.pow_mod,←Nat.mod_mod_of_dvd n (by decide : 2∣4)]
  have h := Nat.mod_lt n (by decide : 0<4)
  interval_cases n%4 <;> decide

/-- Every coprime sum of two squares >2 has an odd prime factor. -/
theorem odd_prime_of_coprime_sum_squares {b c : ℕ} (hcop : b.Coprime c)
    (hgt : 2<b^2+c^2) : ∃ l : ℕ, l.Prime ∧ 2<l ∧ l∣b^2+c^2 := by
  let G := b^2+c^2
  have hn4 : ¬4∣G := by
    intro h
    have hmod : G%4=0 := Nat.dvd_iff_mod_eq_zero.mp h
    dsimp [G] at hmod
    rw [Nat.add_mod,square_mod_four,square_mod_four] at hmod
    have hb : 2∣b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hc : 2∣c := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hg := Nat.dvd_gcd hb hc
    rw [hcop.gcd_eq_one] at hg
    exact (by decide : ¬2∣(1:ℕ)) hg
  by_cases h2 : 2∣G
  · obtain ⟨d,hd⟩ := h2
    have hd1 : d≠1 := by
      intro h
      rw [h,mul_one] at hd
      omega
    have hd2 : ¬2∣d := by
      intro hh
      obtain ⟨r,hr⟩ := hh
      apply hn4
      exact ⟨r,by rw [hd,hr]; ring⟩
    obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hd1
    have hl2 : 2<l := by
      have hh := hl.two_le
      by_contra! h
      have hEq : l=2 := by omega
      exact hd2 (hEq ▸ hld)
    exact ⟨l,hl,hl2,by change l∣G; rw [hd]; exact dvd_mul_of_dvd_right hld _⟩
  · obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd (show G≠1 by omega)
    have hl2 : 2<l := by
      have hh := hl.two_le
      by_contra! h
      have hEq : l=2 := by omega
      exact h2 (hEq ▸ hld)
    exact ⟨l,hl,hl2,hld⟩

/-- Each dyadic layer in a difference of even powers forces an odd prime
of exact multiplicative order 2^(j+2) in the complementary base. -/
theorem difference_dyadic_layer {a b c q K j : ℕ}
    (ha : 0<a) (hb : 0<b) (hq : 0<q) (hcop : a.Coprime b)
    (hj : j+2≤K) (he : a^q+b^(2^K)=c^(2^K)) :
    ∃ l : ℕ, l.Prime ∧ 2<l ∧ l∣a ∧
      l∣b^(2^(j+1))+c^(2^(j+1)) ∧ 2^(j+2)∣l-1 := by
  have hbc : b<c := by
    by_contra! hh
    have hle := Nat.pow_le_pow_left hh (2^K)
    have hpos := pow_pos ha q
    omega
  have hBC : b.Coprime c := coprime_bc_de_ab (pow_pos (by decide) _) (pow_pos (by decide) _) he hcop
  let B := b^(2^j)
  let C := c^(2^j)
  have hB : 0<B := pow_pos hb _
  have hC : 1<C := by
    have h1 : 2≤c := by omega
    have h2 := Nat.le_self_pow (show 2^j≠0 by positivity) c
    omega
  have hBC' : B.Coprime C := (hBC.pow_left _).pow_right _
  have hgt : 2<B^2+C^2 := by nlinarith
  obtain ⟨l,hl,hl2,hlG⟩ := odd_prime_of_coprime_sum_squares hBC' hgt
  have hlSum : l∣b^(2^(j+1))+c^(2^(j+1)) := by
    dsimp [B,C] at hlG
    simpa only [←pow_mul,←pow_succ] using hlG
  have hD : l∣c^(2^(j+2))-b^(2^(j+2)) := by
    rw [show j+2=(j+1)+1 by omega,pow_succ, pow_mul,pow_mul,sq_tsub_sq]
    exact dvd_mul_of_dvd_left (by simpa [add_comm] using hlSum) _
  have hdiv : 2^(j+2)∣(2:ℕ)^K := pow_dvd_pow _ hj
  have hD' := hD.trans (Nat.pow_sub_pow_dvd_pow_sub_pow c b hdiv)
  have hsub : c^(2^K)-b^(2^K)=a^q := by omega
  have hla : l∣a := hl.dvd_of_dvd_pow (hsub ▸ hD')
  have hS := output_prime_two_power_support (p:=l) (k:=j+1) (a:=b) (b:=c)
    (c:=b^(2^(j+1))+c^(2^(j+1))) (x:=2^(j+1)) (y:=2^(j+1)) (z:=1)
    hl hl2 (dvd_refl _) (dvd_refl _) (by positivity) (by positivity) (by decide) hBC
    (by simp) hlSum
  exact ⟨l,hl,hl2,hla,hlSum,hS⟩

/-- The spectral coordinate retains the exact chosen layer, making overlap
of prime divisors of distinct dyadic layers impossible. -/
theorem dyadic_layer_order {b c j l : ℕ} (hl : l.Prime) (hl2 : 2<l)
    (hcop : b.Coprime c) (hG : l∣b^(2^(j+1))+c^(2^(j+1))) :
    letI : Fact l.Prime := ⟨hl⟩
    orderOf ((c:ZMod l)/(b:ZMod l))=2^(j+2) := by
  letI : Fact l.Prime := ⟨hl⟩
  letI : Fact (2<l) := ⟨hl2⟩
  have hZ := (ZMod.natCast_eq_zero_iff _ _).mpr hG
  push_cast at hZ
  have hnexp : 2^(j+1)≠0 := by positivity
  have hbz : (b:ZMod l)≠0 := by
    intro hh
    rw [hh,zero_pow hnexp,zero_add] at hZ
    have hcz := eq_zero_of_pow_eq_zero hZ
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff b l).mp hh)
      ((ZMod.natCast_eq_zero_iff c l).mp hcz)
    rw [hcop.gcd_eq_one] at hd
    exact hl.not_dvd_one hd
  let u : ZMod l := (c:ZMod l)/(b:ZMod l)
  have hU : u^(2^(j+1)) = -1 := by
    unfold u
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ hbz)).mpr
    linear_combination hZ
  have h1 : (u^(2^(j+1)))^2=1 := by rw [hU]; ring
  have h2 : u^(2^(j+1))≠1 := by rw [hU]; exact ZMod.neg_one_ne_one
  have hord : orderOf (u^(2^(j+1)))=2 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one h1)).resolve_left
      (fun h => h2 (orderOf_eq_one_iff.mp h))
  exact order_lift_prime_power (by decide : Nat.Prime 2) hord

theorem dyadic_layers_disjoint {b c j k l : ℕ} (hl : l.Prime) (hl2 : 2<l)
    (hcop : b.Coprime c)
    (hj : l∣b^(2^(j+1))+c^(2^(j+1))) (hk : l∣b^(2^(k+1))+c^(2^(k+1))) : j=k := by
  letI : Fact l.Prime := ⟨hl⟩
  have hEq : (2:ℕ)^(j+2)=2^(k+2) := (dyadic_layer_order hl hl2 hcop hj).symm.trans
    (dyadic_layer_order hl hl2 hcop hk)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (show j+2<k+2 by omega))) hEq
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (show k+2<j+2 by omega))) hEq.symm

/-- A genuine difference with both exponents 2^K has K-1 distinct odd
prime divisors of the isolated base, with each layer certified. -/
theorem difference_dyadic_injection {a b c q K : ℕ}
    (ha : 0<a) (hb : 0<b) (hq : 0<q) (hcop : a.Coprime b)
    (he : a^q+b^(2^K)=c^(2^K)) :
    ∃ f : Fin (K-1) → ℕ, Function.Injective f ∧
      ∀ i, (f i).Prime ∧ 2<f i ∧ f i∣a ∧
        f i∣b^(2^(i.val+1))+c^(2^(i.val+1)) ∧ 2^(i.val+2)∣f i-1 := by
  classical
  have hBC : b.Coprime c := coprime_bc_de_ab (pow_pos (by decide) _) (pow_pos (by decide) _) he hcop
  have h : ∀ i : Fin (K-1), ∃ l : ℕ, l.Prime ∧ 2<l ∧ l∣a ∧
      l∣b^(2^(i.val+1))+c^(2^(i.val+1)) ∧ 2^(i.val+2)∣l-1 := by
    intro i
    exact difference_dyadic_layer ha hb hq hcop (by have := i.isLt; omega) he
  choose f hf using h
  refine ⟨f,?_,hf⟩
  intro i k hik
  apply Fin.ext
  have h1 := hf i
  have h2 := hf k
  rw [←hik] at h2
  exact dyadic_layers_disjoint h1.1 h1.2.1 hBC h1.2.2.2.1 h2.2.2.2.1

#print axioms dyadic_layer_order
#print axioms dyadic_layers_disjoint
#print axioms difference_dyadic_injection
#print axioms odd_prime_of_coprime_sum_squares
#print axioms difference_dyadic_layer
end ATK.BealTwoAdicDifference
