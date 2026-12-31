import ATK.BealPrimePowerChannel20261231

namespace ATK.BealPrimePowerChannel
open ATK.BealFermatDescent ATK.BealOddPrimeFactor ATK.BealOddPrimeResidualConsumer

private theorem full_order_dvd_card_sub_one {l p k : ℕ} (hl : l.Prime) (hp : p.Prime)
    {u : ZMod l} (h : orderOf u=p^(k+1)) : p^(k+1)∣l-1 := by
  letI : Fact l.Prime := ⟨hl⟩
  have hU : u^(p^(k+1))=1 := h ▸ pow_orderOf_eq_one u
  have hn : u≠0 := by
    intro hh
    rw [hh,zero_pow (pow_ne_zero _ hp.ne_zero)] at hU
    exact zero_ne_one hU
  rw [←h]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

/-- Each repeated odd prime POWER forces a nonramified output prime with
the full power dividing its predecessor. No loss of the order exponent. -/
theorem sum_prime_power_support {a b c p q k : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : 2<q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : a.Coprime b)
    (he : a^(p^(k+1))+b^(p^(k+1))=c^q) :
    ∃ l : ℕ, l.Prime ∧ l∣c ∧ p^(k+1)∣l-1 ∧ l≠p := by
  have hnew : (a^(p^k))^p+(b^(p^k))^p=c^q := by
    rw [←pow_mul,←pow_mul,←pow_succ]
    exact he
  have hab' := (hab.pow_left (p^k)).pow_right (p^k)
  obtain ⟨G,l,hG,hl,hlc,hlp,hlG⟩ := sum_repeated_prime_exact_quotient hp hodd hq
    (pow_pos ha _) (pow_pos hb _) hc hab' hnew
  letI : Fact l.Prime := ⟨hl⟩
  have hord := sum_quotient_order_exact (pow_pos ha _) hp hodd hab' hG hl hlp hlG
  push_cast at hord
  have ho : Odd (p^k) := hodd.pow
  rw [←ho.neg_pow,←div_pow] at hord
  exact ⟨l,hl,hlc,full_order_dvd_card_sub_one hl hp (order_lift_prime_power hp hord),hlp⟩

/-- Full common odd prime-power support in the difference orientation. -/
theorem difference_prime_power_support {a b c p q k : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b)
    (he : a^q+b^(p^(k+1))=c^(p^(k+1))) :
    ∃ l : ℕ, l.Prime ∧ l∣a ∧ p^(k+1)∣l-1 ∧ l≠p := by
  let B := b^(p^k)
  let C := c^(p^k)
  have hB : 0<B := pow_pos hb _
  have hab' : a.Coprime B := hab.pow_right _
  have hnew : a^q+B^p=C^p := by
    dsimp [B,C]
    rw [←pow_mul,←pow_mul,←pow_succ]
    exact he
  have hBC : B<C := by
    by_contra! hn
    have hle := Nat.pow_le_pow_left hn p
    have hpos := pow_pos ha q
    omega
  let D := C-B
  have hCD : C=B+D := by dsimp [D]; omega
  have hfac : D*geometricDifference B C p=a^q := by
    have hh := geometricDifference_factor hCD p
    omega
  have hBD : B.Coprime D := by
    apply Nat.coprime_of_dvd
    intro l hl hlB hlD
    have hla : l∣a := by
      apply hl.dvd_of_dvd_pow (n:=q)
      rw [←hfac]
      exact dvd_mul_of_dvd_left hlD _
    have hh := Nat.dvd_gcd hla hlB
    rw [hab'.gcd_eq_one] at hh
    exact hl.not_dvd_one hh
  obtain ⟨l,hl,hla,hlp,hlG⟩ := difference_repeated_prime_exact_quotient hp hodd hq ha hB hab' hnew
  letI : Fact l.Prime := ⟨hl⟩
  have hord := difference_quotient_order_exact hCD hBD hp hl hlp hlG
  dsimp [B,C] at hord
  push_cast at hord
  rw [←div_pow] at hord
  exact ⟨l,hl,hla,full_order_dvd_card_sub_one hl hp (order_lift_prime_power hp hord),hlp⟩

#print axioms sum_prime_power_support
#print axioms difference_prime_power_support
end ATK.BealPrimePowerChannel
