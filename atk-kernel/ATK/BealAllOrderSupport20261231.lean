import ATK.BealOddRamifiedSupport20261231

namespace ATK.BealOddRamifiedFactor
open ATK.BealFermatDescent

theorem square_pair_quotient_two (B C : ℕ) :
    geometricDifference B C 2 = B+C := by
  simp [geometricDifference,add_comm]

theorem square_mod_four_of_not_two_dvd {u : ℕ} (hu : ¬2∣u^2) :
    u^2 % 4=1 := by
  have h : ¬ 2∣u := fun h => hu (dvd_pow h (by decide))
  have hmod : u%2=1 := by rw [Nat.dvd_iff_mod_eq_zero] at h; omega
  exact odd_square_mod4 u hmod

/-- A later dyadic factor is also fresh, since the two bases are now squares.
The only possible loss is the first dyadic factor. -/
theorem two_fresh_divisor_of_squares {B C d u v : ℕ}
    (hB : 2≤B) (hd : 0<d) (hC : C=B+d) (hcop : d.Coprime B)
    (hBs : B=u^2) (hCs : C=v^2) :
    ∃ r : ℕ, r.Prime ∧ r∣geometricDifference B C 2 ∧ ¬r∣d := by
  let Q := geometricDifference B C 2
  have hp : Nat.Prime 2 := Nat.prime_two
  have hBC : B<C := by omega
  have hQ : 2<Q := odd_prime_quotient_gt_order hB hBC hp
  by_contra! hn
  have huniq : ∀ {r}, r.Prime → r∣Q → r=2 := fun hr hrQ =>
    common_prime_is_order hC hcop hp hr (hn _ hr hrQ) hrQ
  have hqpow := Nat.eq_prime_pow_of_unique_prime_dvd (show Q≠0 by omega) huniq
  obtain ⟨r,hr,hrQ⟩ := Nat.exists_prime_and_dvd (show Q≠1 by omega)
  have hrp := huniq hr hrQ
  have h2d : 2∣d := hrp ▸ hn r hr hrQ
  have h2B : ¬2∣B := by
    intro h
    have hg := Nat.dvd_gcd h2d h
    rw [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have h2C : ¬2∣C := by
    intro h
    have hb := Nat.dvd_sub h h2d
    have he : C-d=B := by omega
    exact h2B (he ▸ hb)
  have hBu : ¬2∣u^2 := hBs ▸ h2B
  have hCv : ¬2∣v^2 := hCs ▸ h2C
  have hB4 : B%4=1 := hBs.symm ▸ square_mod_four_of_not_two_dvd hBu
  have hC4 : C%4=1 := hCs.symm ▸ square_mod_four_of_not_two_dvd hCv
  have hQ4 : Q%4=2 := by
    dsimp[Q]
    rw [square_pair_quotient_two,Nat.add_mod,hB4,hC4]
  have hk : 2≤Q.primeFactorsList.length := by
    by_contra! h
    have hh : Q.primeFactorsList.length=0 ∨ Q.primeFactorsList.length=1 := by omega
    rcases hh with hh|hh <;> rw [hh] at hqpow <;> norm_num at hqpow <;> omega
  have h4 : 4∣Q := by
    rw [hqpow]
    exact pow_dvd_pow 2 hk
  have hh := Nat.dvd_iff_mod_eq_zero.mp h4
  omega

theorem prime_list_product_pos (orders : List ℕ)
    (h : ∀ p∈orders,p.Prime) : 0<orders.prod := by
  induction orders with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h p (by simp)).pos (ih (fun q hq=>h q (by simp [hq])))

theorem mem_two_dvd_product (orders : List ℕ) (h : 2∈orders) :
    2∣orders.prod := by
  induction orders with
  | nil => simp at h
  | cons p ps ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with hp|ht
    · rw [←hp];exact dvd_mul_right _ _
    · exact dvd_trans (ih ht) (dvd_mul_left _ _)

theorem fresh_prime_card_step {d D Q r : ℕ} (hD : D≠0)
    (hdD : d∣D) (hQD : Q∣D) (hr : r.Prime) (hrQ : r∣Q) (hrnot : ¬r∣d) :
    d.primeFactors.card+1 ≤ D.primeFactors.card := by
  have hrD : r∈D.primeFactors := hr.mem_primeFactors (dvd_trans hrQ hQD) hD
  have hrnot' : r∉d.primeFactors := fun h => hrnot (Nat.dvd_of_mem_primeFactors h)
  have hsub : d.primeFactors ⊆ D.primeFactors := by
    intro q hq
    exact (Nat.prime_of_mem_primeFactors hq).mem_primeFactors
      (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hdD) hD
  have hc := Finset.card_le_card (Finset.insert_subset hrD hsub)
  rwa [Finset.card_insert_of_notMem hrnot'] at hc

/-- For the complete common order, at most one factor is lost:
the first dyadic step. All odd and later dyadic factors force new primes.
No prime-to-order restriction and no exponent bound. -/
theorem all_order_factor_support (orders : List ℕ) {B C D : ℕ}
    (hB : 2≤B) (hBC : B<C) (hD : 0<D)
    (hEq : D+B^orders.prod=C^orders.prod)
    (hcop : D.Coprime B) (hm : ∀ p∈orders,p.Prime) :
    orders.length ≤ D.primeFactors.card+(if 2∈orders then 1 else 0) := by
  induction orders generalizing D with
  | nil => simp
  | cons p ps ih =>
    have hp := hm p (by simp)
    have hps : ∀ q∈ps,q.Prime := fun q hq=>hm q (by simp [hq])
    have ht := prime_list_product_pos ps hps
    let B' := B^ps.prod
    let C' := C^ps.prod
    have hB' : 2≤B' := by
      have h := Nat.pow_le_pow_right (show 0<B by omega) (show 1≤ps.prod by omega)
      simpa [B'] using hB.trans (by simpa using h)
    have hBC' : B'<C' := Nat.pow_lt_pow_left hBC ht.ne'
    let d := C'-B'
    have hd : 0<d := by dsimp[d];omega
    have hdEq : C'=B'+d := by dsimp[d];omega
    let Q := geometricDifference B' C' p
    have hEq' : D+B'^p=C'^p := by
      simp only [List.prod_cons] at hEq
      dsimp[B',C']
      rw [←pow_mul,←pow_mul,mul_comm ps.prod p]
      exact hEq
    have hfac : D=d*Q := by
      have h := geometricDifference_factor hdEq p
      dsimp[Q]
      omega
    have hdD : d∣D := ⟨Q,hfac⟩
    have hQD : Q∣D := by rw [hfac];exact dvd_mul_left _ _
    have hcopd := hcop.of_dvd_left hdD
    have hEqd : d+B^ps.prod=C^ps.prod := by change d+B'=C';omega
    have hi := ih hd hEqd hcopd hps
    by_cases hpt : p=2
    · by_cases ht2 : 2∈ps
      · obtain ⟨k,hk⟩ := mem_two_dvd_product ps ht2
        have hBs : B'=(B^k)^2 := by dsimp[B'];rw [←pow_mul,mul_comm k 2,←hk]
        have hCs : C'=(C^k)^2 := by dsimp[C'];rw [←pow_mul,mul_comm k 2,←hk]
        obtain ⟨r,hr,hrQ,hrnot⟩ := two_fresh_divisor_of_squares hB' hd hdEq
          (hcopd.pow_right _) hBs hCs
        have hinc := fresh_prime_card_step hD.ne' hdD hQD hr (show r∣Q by simpa [Q,hpt] using hrQ) hrnot
        simp [hpt,ht2] at hi ⊢
        omega
      · have hsub : d.primeFactors ⊆ D.primeFactors := by
          intro q hq
          exact (Nat.prime_of_mem_primeFactors hq).mem_primeFactors
            (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hdD) hD.ne'
        have hc := Finset.card_le_card hsub
        simp [hpt,ht2] at hi ⊢
        omega
    · obtain ⟨r,hr,hrQ,hrnot⟩ := odd_prime_fresh_divisor hB' hd hdEq
        (hcopd.pow_right _) hp (hp.odd_of_ne_two hpt)
      have hinc := fresh_prime_card_step hD.ne' hdD hQD hr hrQ hrnot
      have hpt' : 2≠p := Ne.symm hpt
      simp [hpt'] at hi ⊢
      omega

theorem actual_all_order_support (orders : List ℕ)
    {a b c x u v : ℕ} (ha : 0<a) (hb : 2≤b) (hx : 0<x) (hu : 0<u)
    (hcop : a.Coprime b) (hm : ∀ p∈orders,p.Prime)
    (he : a^x+b^(orders.prod*u)=c^(orders.prod*v)) :
    orders.length ≤ a.primeFactors.card+(if 2∈orders then 1 else 0) := by
  have hEq : a^x+(b^u)^orders.prod=(c^v)^orders.prod := by
    rw [←pow_mul,←pow_mul,mul_comm u orders.prod,mul_comm v orders.prod]
    exact he
  have hb' : 2≤b^u := by
    have h := Nat.pow_le_pow_right (show 0<b by omega) (show 1≤u by omega)
    exact hb.trans (by simpa using h)
  have hBC : b^u<c^v := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h orders.prod
    have hpos : 0<a^x := pow_pos ha _
    omega
  have h := all_order_factor_support orders hb' hBC (pow_pos ha _) hEq
    ((hcop.pow_left x).pow_right u) hm
  rwa [Nat.primeFactors_pow a hx.ne'] at h

theorem actual_gcd_multiplicity_le_support_with_dyadic_loss
    {a b c x y z : ℕ} (ha : 0<a) (hb : 2≤b) (hx : 0<x) (hy : 0<y)
    (hcop : a.Coprime b) (he : a^x+b^y=c^z) :
    (Nat.gcd y z).primeFactorsList.length ≤ a.primeFactors.card+
      (if 2∈(Nat.gcd y z).primeFactorsList then 1 else 0) := by
  let g := Nat.gcd y z
  have hg : g≠0 := (Nat.gcd_pos_of_pos_left z hy).ne'
  let os := g.primeFactorsList
  have hos : os.prod=g := Nat.prod_primeFactorsList hg
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left y z
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right y z
  have hu0 : 0<u := by
    by_contra! h
    have hh : u=0 := by omega
    simp [hh] at hu
    omega
  have hE : a^x+b^(os.prod*u)=c^(os.prod*v) := by rw [hos,←hu,←hv];exact he
  exact actual_all_order_support os ha hb hx hu0 hcop (fun p hp=>Nat.prime_of_mem_primeFactorsList hp) hE

#print axioms square_pair_quotient_two
#print axioms square_mod_four_of_not_two_dvd
#print axioms two_fresh_divisor_of_squares
#print axioms prime_list_product_pos
#print axioms mem_two_dvd_product
#print axioms fresh_prime_card_step
#print axioms all_order_factor_support
#print axioms actual_all_order_support
#print axioms actual_gcd_multiplicity_le_support_with_dyadic_loss
end ATK.BealOddRamifiedFactor
