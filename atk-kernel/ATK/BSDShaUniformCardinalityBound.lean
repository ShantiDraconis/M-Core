import ATK.FiniteTorsionCardBounds
import ATK.BSDShaUniformPrimeSupport
import Mathlib.Data.Nat.Factorization.Defs
open scoped BigOperators
namespace ATK.BSDShaUniformCardinalityBound
open ATK.FiniteTorsionLayers ATK.FiniteTorsionCardBounds
open Field Classical
variable (G : Type*) [AddCommGroup G]

theorem card_layer_prod_le {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, Finite (layer G (f i))) :
    Finite (layer G (∏ i ∈ S, f i)) ∧
      Nat.card (layer G (∏ i ∈ S, f i)) ≤ ∏ i ∈ S, Nat.card (layer G (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    letI : Subsingleton (layer G 1) := ⟨fun a b => by
      apply Subtype.ext
      have ha : 1 • a.val = 0 := a.property
      have hb : 1 • b.val = 0 := b.property
      simpa only [one_nsmul] using ha.trans hb.symm⟩
    exact ⟨inferInstance, Finite.card_le_one_iff_subsingleton.mpr inferInstance⟩
  | @insert i S hi ih =>
    obtain ⟨hfin,hcard⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hfi := hf i (Finset.mem_insert_self i S)
    simp only [Finset.prod_insert hi]
    exact ⟨finite_layer_mul G _ _ hfi hfin,
      (card_layer_mul_le G _ _ hfi hfin).trans (Nat.mul_le_mul_left _ hcard)⟩

theorem card_group_le_prime_factorization {n : ℕ} (hn : 0 < n)
    (hkill : ∀ x : G, n • x = 0)
    (hprime : ∀ p ∈ n.factorization.support, Finite (layer G p)) :
    Nat.card G ≤ ∏ p ∈ n.factorization.support, (Nat.card (layer G p))^(n.factorization p) := by
  classical
  have hfac : ∏ p ∈ n.factorization.support, p^(n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have hpow : ∀ p ∈ n.factorization.support, Finite (layer G (p^(n.factorization p))) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
    exact finite_positive_layer_of_prime_layers G
      (fun q hq => by
        by_cases hqmem : q ∈ n.factorization.support
        · exact hprime q hqmem
        · have hndvd : ¬ q ∣ n := by
            intro hdiv
            exact hqmem ((Nat.support_factorization n).symm ▸ Nat.mem_primeFactors.mpr ⟨hq,hdiv,hn.ne'⟩)
          have hc : n.Coprime q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
          have hz (a : layer G q) : a.val = 0 :=
            primary_support_of_uniform_exponent G (k:=1) hc hkill a.val
              (by simpa only [pow_one] using (show q • a.val = 0 from a.property))
          letI : Subsingleton (layer G q) :=
            ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
          infer_instance)
      (p^(n.factorization p)) (pow_pos hpr.pos _)
  obtain ⟨hfinite,hbound⟩ := card_layer_prod_le G n.factorization.support
    (fun p => p^(n.factorization p)) hpow
  rw [hfac] at hfinite hbound
  letI : Finite (layer G n) := hfinite
  have hinj : Function.Injective (fun x : G => (⟨x,hkill x⟩ : layer G n)) :=
    fun x y h => congrArg (fun a : layer G n => a.val) h
  have h₁ := Nat.card_le_card_of_injective _ hinj
  apply (h₁.trans hbound).trans
  apply Finset.prod_le_prod'
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  exact card_prime_power_layers G p hpr (hprime p hp) (n.factorization p)

open ATK.BSDRefinada
theorem sha_card_le_factorization (E : WeierstrassCurve ℚ) {n : ℕ} (hn : 0 < n)
    (hkill : ∀ a : sha E, n • a = 0)
    (hp : ∀ p ∈ n.factorization.support, Finite {a : sha E // p • a = 0}) :
    Nat.card (sha E) ≤ ∏ p ∈ n.factorization.support,
      (Nat.card {a : sha E // p • a = 0})^(n.factorization p) := by
  classical
  exact card_group_le_prime_factorization (sha E) hn hkill hp
#print axioms card_layer_prod_le
#print axioms card_group_le_prime_factorization
#print axioms sha_card_le_factorization
end ATK.BSDShaUniformCardinalityBound
