import ATK.BealAllOrderSupport20261231
import ATK.BealOddPrimeSumChannel20261231

namespace ATK.BealOddRamifiedFactor
open ATK.BealOddPrimeSumChannel

private theorem two_pow_gt_succ (k : ℕ) (hk : 2≤k) : k+1<2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 2≤k
    · have hh := ih h
      rw [pow_succ]
      omega
    · have hk' : k=1 := by omega
      subst k
      decide

theorem odd_sum_quotient_gt_prime {A B p Q : ℕ}
    (ha : 2≤A) (hb : 2≤B) (hp : p.Prime) (ho : Odd p)
    (he : (A+B)*Q=A^p+B^p) : p<Q := by
  have hp3 : 3≤p := by
    have hp2 := hp.two_le
    obtain ⟨k,hk⟩ := ho
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hn' : p=n+1 := hn
  have hn2 : 2≤n := by omega
  have h2 : p<2^n := by rw [hn']; exact two_pow_gt_succ n hn2
  have hA : A*2^n≤A^p := by
    rw [hn',pow_succ,mul_comm A (2^n)]
    exact Nat.mul_le_mul_right A (Nat.pow_le_pow_left ha n)
  have hB : B*2^n≤B^p := by
    rw [hn',pow_succ,mul_comm B (2^n)]
    exact Nat.mul_le_mul_right B (Nat.pow_le_pow_left hb n)
  have hh : (A+B)*2^n≤(A+B)*Q := by
    rw [add_mul,he];exact Nat.add_le_add hA hB
  have hle : 2^n≤Q := Nat.le_of_mul_le_mul_left hh (by omega)
  omega

theorem ramified_odd_sum_quotient_valuation {A B p Q : ℕ}
    (ha : 2≤A) (hb : 2≤B) (hab : A.Coprime B) (hp : p.Prime) (ho : Odd p)
    (he : (A+B)*Q=A^p+B^p) (hpd : p∣A+B) :
    padicValNat p Q=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpA : ¬p∣A := by
    intro h
    have hpB : p∣B := by simpa using Nat.dvd_sub hpd h
    have hd := Nat.dvd_gcd h hpB
    rw [hab.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hQ := odd_sum_quotient_gt_prime ha hb hp ho he
  have hv := padicValNat.pow_add_pow ho hpd hpA ho
  rw [←he,padicValNat.mul (by omega) (by omega),padicValNat_self] at hv
  omega

theorem odd_sum_prime_fresh_divisor {A B p Q : ℕ}
    (ha : 2≤A) (hb : 2≤B) (hab : A.Coprime B) (hp : p.Prime) (ho : Odd p)
    (he : (A+B)*Q=A^p+B^p) :
    ∃ r : ℕ, r.Prime ∧ r∣Q ∧ ¬r∣A+B := by
  have hQ := odd_sum_quotient_gt_prime ha hb hp ho he
  have hp2 := hp.two_le
  by_contra! hn
  have huniq : ∀ {r}, r.Prime → r∣Q → r=p := fun hr hrQ =>
    sum_quotient_common_prime (by omega) hp ho hab he hr (hn _ hr hrQ) hrQ
  have hqpow := Nat.eq_prime_pow_of_unique_prime_dvd (show Q≠0 by omega) huniq
  obtain ⟨r,hr,hrQ⟩ := Nat.exists_prime_and_dvd (show Q≠1 by omega)
  have hrp := huniq hr hrQ
  have hpd : p∣A+B := hrp ▸ hn r hr hrQ
  have hv := ramified_odd_sum_quotient_valuation ha hb hab hp ho he hpd
  letI : Fact p.Prime := ⟨hp⟩
  rw [hqpow,padicValNat.prime_pow] at hv
  have h : Q=p := by rw [hqpow,hv,pow_one]
  omega

/-- Each odd prime factor of the common additive order (including
ramified factors) forces an additional distinct output prime. -/
theorem odd_sum_factor_support (orders : List ℕ) {A B D : ℕ}
    (ha : 2≤A) (hb : 2≤B) (hab : A.Coprime B)
    (hD : 0<D) (he : A^orders.prod+B^orders.prod=D)
    (hm : ∀ p∈orders,p.Prime ∧ Odd p) :
    orders.length ≤ D.primeFactors.card := by
  induction orders generalizing D with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,ho⟩ := hm p (by simp)
    have hps : ∀ q∈ps,q.Prime ∧ Odd q := fun q hq=>hm q (by simp [hq])
    have ht := odd_prime_product_pos ps hps
    let A' := A^ps.prod
    let B' := B^ps.prod
    have ha' : 2≤A' := by
      have h := Nat.pow_le_pow_right (show 0<A by omega) (show 1≤ps.prod by omega)
      simpa [A'] using ha.trans (by simpa using h)
    have hb' : 2≤B' := by
      have h := Nat.pow_le_pow_right (show 0<B by omega) (show 1≤ps.prod by omega)
      simpa [B'] using hb.trans (by simpa using h)
    have hab' : A'.Coprime B' := (hab.pow_left _).pow_right _
    obtain ⟨Q,hQ⟩ := ho.nat_add_dvd_pow_add_pow (x:=A') (y:=B')
    have hQ' : (A'+B')*Q=A'^p+B'^p := hQ.symm
    have he' : A'^p+B'^p=D := by
      simp only [List.prod_cons] at he
      dsimp[A',B']
      rw [←pow_mul,←pow_mul,mul_comm ps.prod p]
      exact he
    have hf : D=(A'+B')*Q := (hQ'.trans he').symm
    have hdD : A'+B'∣D := ⟨Q,hf⟩
    have hQD : Q∣D := by rw [hf];exact dvd_mul_left _ _
    obtain ⟨r,hr,hrQ,hrnot⟩ := odd_sum_prime_fresh_divisor ha' hb' hab' hp ho hQ'
    have hinc := fresh_prime_card_step hD.ne' hdD hQD hr hrQ hrnot
    have hi := ih (D:=A'+B') (by omega) rfl hps
    simp only [List.length_cons]
    omega

theorem actual_odd_sum_order_support (orders : List ℕ)
    {a b c x u v : ℕ} (ha : 2≤a) (hb : 2≤b) (hc : 0<c) (hx : 0<x)
    (hu : 0<u) (hv : 0<v) (hab : a.Coprime b)
    (hm : ∀ p∈orders,p.Prime ∧ Odd p)
    (h : a^(orders.prod*u)+b^(orders.prod*v)=c^x) :
    orders.length ≤ c.primeFactors.card := by
  have he : (a^u)^orders.prod+(b^v)^orders.prod=c^x := by
    rw [←pow_mul,←pow_mul,mul_comm u orders.prod,mul_comm v orders.prod]
    exact h
  have ha' : 2≤a^u := ha.trans (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤u by omega))
  have hb' : 2≤b^v := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤v by omega))
  have hh := odd_sum_factor_support orders ha' hb' ((hab.pow_left u).pow_right v)
    (pow_pos hc _) he hm
  rwa [Nat.primeFactors_pow c hx.ne'] at hh

#print axioms odd_sum_quotient_gt_prime
#print axioms ramified_odd_sum_quotient_valuation
#print axioms odd_sum_prime_fresh_divisor
#print axioms odd_sum_factor_support
#print axioms actual_odd_sum_order_support
end ATK.BealOddRamifiedFactor
