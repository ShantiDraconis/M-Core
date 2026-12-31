import ATK.BealCompositeDifference20261231
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card

/-! Prime-support obstruction for an arbitrary complete factor chain in a
primitive power difference. The full quotient factors are retained. The
coprimality with the shared order separates the unramified factors. -/
namespace ATK.BealFactorChain
open ATK.BealPowerGapBounds ATK.BealFermatDescent

theorem power_gap_coprime_quotient {B C d n : ℕ} (hC : C=B+d)
    (hcopB : d.Coprime B) (hcopOrder : d.Coprime (n+1)) :
    d.Coprime (geometricDifference B C (n+1)) := by
  by_contra hc
  change Nat.gcd d (geometricDifference B C (n+1)) ≠ 1 at hc
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd hc
  have hpd := dvd_trans hpg (Nat.gcd_dvd_left d (geometricDifference B C (n+1)))
  have hpQ := dvd_trans hpg (Nat.gcd_dvd_right d (geometricDifference B C (n+1)))
  have hmod : C ≡ B [MOD p] := by
    rw [hC,Nat.ModEq,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hpd,add_zero,Nat.mod_mod]
  have hg := geometricDifference_mod hmod n
  have hpProd : p∣(n+1)*B^n := by
    rw [Nat.dvd_iff_mod_eq_zero] at hpQ ⊢
    change geometricDifference B C (n+1)%p = ((n+1)*B^n)%p at hg
    exact hg.symm.trans hpQ
  rcases hp.dvd_mul.mp hpProd with hpm | hpB
  · have hh := Nat.dvd_gcd hpd hpm
    rw [hcopOrder.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  · have hh := Nat.dvd_gcd hpd (hp.dvd_of_dvd_pow hpB)
    rw [hcopB.gcd_eq_one] at hh
    exact hp.not_dvd_one hh

theorem positive_order_product (orders : List ℕ)
    (h : ∀ m∈orders, 2 ≤ m) : 0<orders.prod := by
  induction orders with
  | nil => simp
  | cons m os ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (by have := h m (by simp); omega)
      (ih (fun k hk => h k (by simp [hk])))

/-- Every unramified factor in the shared order contributes a distinct
nontrivial coprime quotient factor of the actual difference. This retains
all original factors (not a single prime-power test). -/
theorem unramified_factor_chain (orders : List ℕ) {D B C : ℕ}
    (hB : 0<B) (hBC : B<C)
    (hEq : D+B^orders.prod=C^orders.prod)
    (hcopB : D.Coprime B) (hcopM : D.Coprime orders.prod)
    (hm : ∀ m∈orders, 2 ≤ m) :
    ∃ qs : List ℕ, qs.length=orders.length ∧ qs.Pairwise Nat.Coprime ∧
      (∀ q∈qs, 1<q ∧ q∣D) ∧ qs.prod∣D := by
  induction orders generalizing D with
  | nil => exact ⟨[],rfl,List.Pairwise.nil,by simp,by simp⟩
  | cons m os ih =>
    have hm2 : 2 ≤ m := hm m (by simp)
    have ht := positive_order_product os (fun k hk => hm k (by simp [hk]))
    let B' := B^os.prod
    let C' := C^os.prod
    have hB' : 0<B' := pow_pos hB _
    have hBC' : B'<C' := Nat.pow_lt_pow_left hBC (by omega)
    let d := C'-B'
    have hd : C'=B'+d := by dsimp [d]; omega
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    simp only [Nat.succ_eq_add_one] at hn
    have hn0 : 0<n := by omega
    let Q := geometricDifference B' C' (n+1)
    have hE : D+B'^(n+1)=C'^(n+1) := by
      simp only [List.prod_cons] at hEq
      dsimp [B',C']
      rw [←pow_mul,←pow_mul,mul_comm os.prod (n+1),←hn]
      exact hEq
    have hfac : D=d*Q := by
      have h := geometricDifference_factor hd (n+1)
      dsimp [Q]
      omega
    have hdD : d∣D := ⟨Q,hfac⟩
    have hQD : Q∣D := by rw [hfac]; exact dvd_mul_left _ _
    have hcopdB := hcopB.of_dvd_left hdD
    have hcopdB' : d.Coprime B' := hcopdB.pow_right _
    have hcopdM := hcopM.of_dvd_left hdD
    have hcopdM' : d.Coprime (n+1) := by
      rw [←hn]
      exact hcopdM.of_dvd_right (by rw [List.prod_cons]; exact dvd_mul_right _ _)
    have hcopdQ : d.Coprime Q := power_gap_coprime_quotient hd hcopdB' hcopdM'
    have hQ : 1<Q := by
      have h := (quotient_endpoint_bounds B' C' n (by omega)).1
      have h1 : 1≤B'^n := pow_pos hB' _
      have h2 := Nat.mul_le_mul_left (n+1) h1
      dsimp [Q]
      omega
    have hEqd : d+B^os.prod=C^os.prod := by change d+B'=C'; omega
    have hcopdt : d.Coprime os.prod :=
      hcopdM.of_dvd_right (by rw [List.prod_cons]; exact dvd_mul_left _ _)
    obtain ⟨qs,hlen,hpair,hmem,hprod⟩ :=
      ih hEqd hcopdB hcopdt (fun k hk => hm k (by simp [hk]))
    refine ⟨Q::qs,by simp [hlen],?_,?_,?_⟩
    · rw [List.pairwise_cons]
      exact ⟨fun r hr => hcopdQ.symm.of_dvd_right (hmem r hr).2,hpair⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hQ,hQD⟩
      · exact ⟨(hmem r hr).1,dvd_trans (hmem r hr).2 hdD⟩
    · rw [List.prod_cons,hfac,mul_comm d Q]
      exact Nat.mul_dvd_mul_left Q hprod

/-- Transfer the entire coprime factor chain to the original independent
exponents. No claim is made when the input base shares a prime with order. -/
theorem actual_unramified_order_chain (orders : List ℕ)
    {a b c x u v : ℕ} (hb : 0<b) (ha : 0<a) (hcop : a.Coprime b)
    (hcopOrder : a.Coprime orders.prod) (hm : ∀ m∈orders, 2 ≤ m)
    (he : a^x+b^(orders.prod*u)=c^(orders.prod*v)) :
    ∃ qs : List ℕ, qs.length=orders.length ∧ qs.Pairwise Nat.Coprime ∧
      (∀ q∈qs, 1<q ∧ q∣a^x) ∧ qs.prod∣a^x := by
  have hE : a^x+(b^u)^orders.prod=(c^v)^orders.prod := by
    rw [←pow_mul,←pow_mul,mul_comm u orders.prod,mul_comm v orders.prod]
    exact he
  have hBC : b^u<c^v := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left h orders.prod
    have h2 : 0<a^x := pow_pos ha _
    omega
  exact unramified_factor_chain orders (pow_pos hb _) hBC hE
    ((hcop.pow_left x).pow_right u) (hcopOrder.pow_left x) hm


#print axioms power_gap_coprime_quotient
#print axioms positive_order_product
#print axioms unramified_factor_chain
#print axioms actual_unramified_order_chain
end ATK.BealFactorChain
