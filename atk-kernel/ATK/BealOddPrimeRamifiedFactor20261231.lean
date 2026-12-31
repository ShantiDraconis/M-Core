import ATK.BealOddPrimeFactor20261231
namespace ATK.BealOddPrimeRamifiedFactor
open ATK.BealFermatDescent ATK.BealOddPrimeValuation ATK.BealOddPrimeFactor

/-- Ramified arm of the exact factor decomposition, all odd repeated primes.
The factor of p is isolated before extracting the q-th powers. -/
theorem difference_ramified_split {a b c p q : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (hpa : p∣a)
    (h : a^q+b^p=c^p) :
    ∃ r s : ℕ, 0<r ∧ 0<s ∧ r.Coprime s ∧ ¬p∣s ∧
      c=b+p^(q-1)*r^q ∧ geometricDifference b c p=p*s^q ∧ a=p*r*s := by
  letI : Fact p.Prime := ⟨hp⟩
  have hbc : b<c := by
    by_contra! hn
    have hle := Nat.pow_le_pow_left hn p
    have hpos := pow_pos ha q
    omega
  let d := c-b
  have hcd : c=b+d := by dsimp [d]; omega
  let G := geometricDifference b c p
  have he : d*G=a^q := by
    have hh := geometricDifference_factor hcd p
    change d*geometricDifference b c p=a^q
    omega
  have hnD : d ≠ 0 := by dsimp [d]; omega
  have hnG : G ≠ 0 := by intro hh; rw [hh,mul_zero] at he; exact (pow_ne_zero _ ha.ne') he.symm
  have hbd : b.Coprime d := by
    apply Nat.coprime_of_dvd
    intro l hl hlb hld
    have hla : l∣a := by
      apply hl.dvd_of_dvd_pow (n:=q)
      rw [←he]; exact dvd_mul_of_dvd_left hld _
    have hh := Nat.dvd_gcd hla hlb
    rw [hab.gcd_eq_one] at hh
    exact hl.not_dvd_one hh
  have hval := ((difference_ramified_valuation hp hodd hq.ne' ha hb hab h).2 hpa).1
  change q*padicValNat p a = padicValNat p d + 1 at hval
  have hmul := congrArg (padicValNat p) he
  rw [padicValNat.mul hnD hnG, padicValNat.pow] at hmul
  have hvG : padicValNat p G = 1 := by omega
  have hpG : p∣G := (dvd_iff_padicValNat_ne_zero hnG).mpr (by omega)
  obtain ⟨H,hG⟩ := hpG
  have hnH : H≠0 := by intro hh; simp [hh] at hG; exact hnG hG
  have hpH : ¬p∣H := by
    have hh := hvG
    rw [hG,padicValNat.mul hp.ne_zero hnH,padicValNat_self] at hh
    exact fun hn => by have hh' := (dvd_iff_padicValNat_ne_zero hnH).mp hn; omega
  have hcop : (p*d).Coprime H := by
    apply Nat.coprime_of_dvd
    intro l hl hld hlH
    have hlG : l∣G := by rw [hG]; exact dvd_mul_of_dvd_right hlH _
    rcases hl.dvd_mul.mp hld with hlp|hld
    · have h := ((Nat.dvd_prime hp).mp hlp).resolve_left hl.ne_one
      exact hpH (h ▸ hlH)
    · have h := common_prime_eq_repeated hcd hbd hp hl hld hlG
      exact hpH (h ▸ hlH)
  have he' : (p*d)*H=a^q := by rw [hG] at he; simpa [mul_assoc,mul_comm,mul_left_comm] using he
  have hnPD : p*d ≠ 0 := mul_ne_zero hp.ne_zero hnD
  obtain ⟨s,hs⟩ := coprime_power_factor hq.ne' hnPD hnH hcop he'
  obtain ⟨R,hR⟩ := coprime_power_factor hq.ne' hnH hnPD hcop.symm (by rw [mul_comm]; exact he')
  have hpR : p∣R := hp.dvd_of_dvd_pow (by rw [←hR]; exact dvd_mul_right _ _)
  obtain ⟨r,hr⟩ := hpR
  have hD : d = p^(q-1)*r^q := by
    rw [hr,mul_pow] at hR
    have hq' : q = (q-1)+1 := by omega
    have hpq : p^q=p*p^(q-1) := by conv_lhs => rw [hq',pow_succ']; 
    rw [hpq,mul_assoc] at hR
    exact Nat.eq_of_mul_eq_mul_left hp.pos hR
  have hA : a=p*r*s := by
    apply Nat.pow_left_injective hq.ne'
    change a^q=(p*r*s)^q
    rw [mul_pow,←hr,←hR,←hs,he']
  have hps : ¬p∣s := fun hh => hpH (by rw [hs]; exact dvd_pow hh hq.ne')
  have hcoprs : r.Coprime s := by
    apply Nat.coprime_of_dvd
    intro l hl hlr hls
    have hld : l∣p*d := by rw [hD]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow hlr hq.ne') _) _
    have hlH : l∣H := by rw [hs]; exact dvd_pow hls hq.ne'
    have hh := Nat.dvd_gcd hld hlH
    rw [hcop.gcd_eq_one] at hh
    exact hl.not_dvd_one hh
  have hpos : 0<r ∧ 0<s := by
    constructor
    · by_contra! hn; have hh : r=0 := by omega
      rw [hh,zero_pow hq.ne',mul_zero] at hD
      exact hnD hD
    · by_contra! hn; have hh : s=0 := by omega
      rw [hh,zero_pow hq.ne'] at hs
      exact hnH hs
  exact ⟨r,s,hpos.1,hpos.2,hcoprs,hps,by rwa [←hD],by rw [show geometricDifference b c p=G from rfl,hG,hs],hA⟩

#print axioms difference_ramified_split
end ATK.BealOddPrimeRamifiedFactor
