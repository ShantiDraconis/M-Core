import ATK.BealOddRamifiedFactor20261231
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card

namespace ATK.BealOddRamifiedFactor
open ATK.BealFermatDescent

theorem odd_prime_product_pos (orders : List ℕ)
    (h : ∀ p∈orders, p.Prime ∧ Odd p) : 0<orders.prod := by
  induction orders with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h p (by simp)).1.pos (ih (fun q hq => h q (by simp [hq])))

/-- Every odd-prime factor of the common order, with multiplicity,
forces a new distinct prime in the isolated contribution, including
ramified odd orders. No coprimality with the common order is assumed. -/
theorem odd_order_factor_support (orders : List ℕ) {B C D : ℕ}
    (hB : 2 ≤ B) (hBC : B<C) (hD : 0<D)
    (hEq : D+B^orders.prod=C^orders.prod)
    (hcop : D.Coprime B)
    (hm : ∀ p∈orders, p.Prime ∧ Odd p) :
    orders.length ≤ D.primeFactors.card := by
  induction orders generalizing D with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,hpod⟩ := hm p (by simp)
    have hps : ∀ q ∈ ps, q.Prime ∧ Odd q := fun q hq => hm q (by simp [hq])
    have ht := odd_prime_product_pos ps hps
    let B' := B^ps.prod
    let C' := C^ps.prod
    have hB' : 2 ≤ B' := by
      have h := Nat.pow_le_pow_right (show 0<B by omega) (show 1≤ps.prod by omega)
      simpa [B'] using hB.trans (by simpa using h)
    have hBC' : B'<C' := Nat.pow_lt_pow_left hBC ht.ne'
    let d := C'-B'
    have hd : 0<d := by dsimp [d]; omega
    have hdEq : C'=B'+d := by dsimp[d]; omega
    let Q := geometricDifference B' C' p
    have hEq' : D+B'^p=C'^p := by
      simp only [List.prod_cons] at hEq
      dsimp [B',C']
      rw [←pow_mul,←pow_mul,mul_comm ps.prod p]
      exact hEq
    have hfac : D=d*Q := by
      have h := geometricDifference_factor hdEq p
      dsimp[Q]
      omega
    have hdD : d∣D := ⟨Q,hfac⟩
    have hQD : Q∣D := by rw [hfac]; exact dvd_mul_left _ _
    have hcopd := hcop.of_dvd_left hdD
    obtain ⟨r,hr,hrQ,hrnot⟩ := odd_prime_fresh_divisor hB' hd hdEq (hcopd.pow_right _) hp hpod
    have hrD : r∈D.primeFactors := hr.mem_primeFactors (dvd_trans hrQ hQD) hD.ne'
    have hrnot' : r∉d.primeFactors := fun h => hrnot (Nat.dvd_of_mem_primeFactors h)
    have hdsub : d.primeFactors ⊆ D.primeFactors := by
      intro q hq
      exact (Nat.prime_of_mem_primeFactors hq).mem_primeFactors
        (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hdD) hD.ne'
    have hc := Finset.card_le_card (Finset.insert_subset hrD hdsub)
    rw [Finset.card_insert_of_notMem hrnot'] at hc
    have hEqd : d+B^ps.prod=C^ps.prod := by change d+B'=C';omega
    have hi := ih hd hEqd hcopd hps
    simp only [List.length_cons]
    omega

/-- Actual powers, with no unramified-order guard. -/
theorem actual_odd_order_support (orders : List ℕ)
    {a b c x u v : ℕ} (ha : 0<a) (hb : 2≤b) (hx : 0<x) (hu : 0<u)
    (hcop : a.Coprime b) (hm : ∀ p∈orders, p.Prime ∧ Odd p)
    (he : a^x+b^(orders.prod*u)=c^(orders.prod*v)) :
    orders.length ≤ a.primeFactors.card := by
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
  have h := odd_order_factor_support orders hb' hBC (pow_pos ha _) hEq
    ((hcop.pow_left x).pow_right u) hm
  rwa [Nat.primeFactors_pow a hx.ne'] at h

/-- All odd shared prime factors including ramified ones. -/
theorem actual_odd_gcd_multiplicity_le_support
    {a b c x y z : ℕ} (ha : 0<a) (hb : 2≤b) (hx : 0<x) (hy : 0<y)
    (hcop : a.Coprime b) (hodd : Odd (Nat.gcd y z))
    (he : a^x+b^y=c^z) :
    (Nat.gcd y z).primeFactorsList.length ≤ a.primeFactors.card := by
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
  have hm : ∀ p∈os,p.Prime ∧ Odd p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    refine ⟨hpp,hpp.odd_of_ne_two ?_⟩
    intro h
    have hD := Nat.dvd_of_mem_primeFactorsList hp
    rw [h] at hD
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hD)
  exact actual_odd_order_support os ha hb hx hu0 hcop hm hE

#print axioms odd_prime_product_pos
#print axioms odd_order_factor_support
#print axioms actual_odd_order_support
#print axioms actual_odd_gcd_multiplicity_le_support
end ATK.BealOddRamifiedFactor
