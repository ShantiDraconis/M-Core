import ATK.BealFactorChain20261231

namespace ATK.BealFactorChain
open ATK.BealPowerGapBounds ATK.BealFermatDescent

/-- Select an actual distinct prime from every nontrivial coprime factor. -/
theorem prime_selection (qs : List ℕ) (hp : qs.Pairwise Nat.Coprime)
    (hm : ∀ q∈qs, 1<q) :
    ∃ ps : List ℕ, ps.length=qs.length ∧ ps.Nodup ∧
      ∀ p∈ps, p.Prime ∧ ∃ q∈qs, p∣q := by
  induction qs with
  | nil => exact ⟨[],rfl,List.nodup_nil,by simp⟩
  | cons q qs ih =>
    rw [List.pairwise_cons] at hp
    obtain ⟨ps,hlen,hnod,hprime⟩ := ih hp.2 (fun q hq => hm q (by simp [hq]))
    obtain ⟨p,hp',hpd⟩ := Nat.exists_prime_and_dvd (show q≠1 by have := hm q (by simp); omega)
    refine ⟨p::ps,by simp [hlen],?_,?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_,hnod⟩
      intro h
      obtain ⟨_,r,hr,hpr⟩ := hprime p h
      exact hp'.ne_one (Nat.eq_one_of_dvd_coprimes (hp.1 r hr) hpd hpr)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hp',q,by simp,hpd⟩
      · obtain ⟨hpr,s,hs,hd⟩ := hprime r hr
        exact ⟨hpr,s,by simp [hs],hd⟩

/-- Quantitative prime-support obstruction: the base must have at least as
many distinct primes as the number of nontrivial factors in a coprime
decomposition of the shared order. This is valid without prime-power bases. -/
theorem actual_unramified_prime_support_bound (orders : List ℕ)
    {a b c x u v : ℕ} (hb : 0<b) (ha : 0<a) (hcop : a.Coprime b)
    (hcopOrder : a.Coprime orders.prod) (hm : ∀ m∈orders, 2 ≤ m)
    (he : a^x+b^(orders.prod*u)=c^(orders.prod*v)) :
    orders.length ≤ a.primeFactors.card := by
  obtain ⟨qs,hlen,hp,hmem,_⟩ := actual_unramified_order_chain orders hb ha hcop hcopOrder hm he
  obtain ⟨ps,hlp,hnod,hpr⟩ := prime_selection qs hp (fun q hq =>(hmem q hq).1)
  have hsub : ps.toFinset ⊆ a.primeFactors := by
    intro p hp'
    obtain ⟨hprime,q,hq,hpd⟩ := hpr p (List.mem_toFinset.mp hp')
    have hpa : p∣a := hprime.dvd_of_dvd_pow (dvd_trans hpd (hmem q hq).2)
    exact hprime.mem_primeFactors hpa ha.ne'
  have hh := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnod,hlp,hlen] at hh
  exact hh

/-- Unbounded two-prime-base family: every common cubic power order of
a prime-to-base integer q≥2 is excluded. No bound on sizes or other exponents. -/
theorem no_two_prime_base_common_cube {a b c x u v q : ℕ}
    (hb : 0<b) (ha : 0<a) (hcop : a.Coprime b)
    (hq : 2 ≤ q) (hcopq : a.Coprime q) (hsmall : a.primeFactors.card ≤ 2)
    (he : a^x+b^(q^3*u)=c^(q^3*v)) : False := by
  have hprod : ([q,q,q] : List ℕ).prod=q^3 := by simp; ring
  have hc : a.Coprime ([q,q,q] : List ℕ).prod := by rw [hprod]; exact hcopq.pow_right 3
  have he' : a^x+b^(([q,q,q]:List ℕ).prod*u)=c^(([q,q,q]:List ℕ).prod*v) := by rw [hprod];exact he
  have h := actual_unramified_prime_support_bound [q,q,q] hb ha hcop hc (by intro m hm; simp at hm; omega) he'
  simp at h
  omega

/-- Exact terminal-facing parameter bound. With no common prime between
the isolated base and the complementary exponent gcd, the number of prime
factors of that gcd, counted with multiplicity, cannot exceed the number
of DISTINCT prime factors of the base. -/
theorem actual_gcd_multiplicity_le_prime_support
    {a b c x y z : ℕ} (ha : 0<a) (hb : 0<b) (hy : 0<y)
    (hcop : a.Coprime b) (horder : a.Coprime (Nat.gcd y z))
    (he : a^x+b^y=c^z) :
    (Nat.gcd y z).primeFactorsList.length ≤ a.primeFactors.card := by
  let g := Nat.gcd y z
  have hg : g≠0 := (Nat.gcd_pos_of_pos_left z hy).ne'
  let os := g.primeFactorsList
  have hos : os.prod=g := Nat.prod_primeFactorsList hg
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left y z
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right y z
  have hE : a^x+b^(os.prod*u)=c^(os.prod*v) := by
    rw [hos,←hu,←hv]
    exact he
  exact actual_unramified_prime_support_bound os hb ha hcop
    (by rw [hos];exact horder)
    (fun m hm => (Nat.prime_of_mem_primeFactorsList hm).two_le) hE


#print axioms prime_selection
#print axioms actual_unramified_prime_support_bound
#print axioms no_two_prime_base_common_cube
#print axioms actual_gcd_multiplicity_le_prime_support
end ATK.BealFactorChain
