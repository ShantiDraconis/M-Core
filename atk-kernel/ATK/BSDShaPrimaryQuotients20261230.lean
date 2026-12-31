import ATK.BSDShaUniformCardinalityBound
open scoped BigOperators
namespace ATK.BSDShaPrimaryQuotients
open ATK.FiniteTorsionLayers ATK.BSDShaUniformCardinalityBound
open Field Classical
variable (G : Type*) [AddCommGroup G]

/-- Multiplication by p^k maps G[p^(k+1)] into G[p].
Its actual kernel is the preceding layer, not a newly assumed quotient. -/
def successiveMap (p k : ℕ) : layer G (p^(k+1)) →+ layer G p :=
  { toFun := fun x => ⟨p^k • x.val, by
      change p • (p^k • x.val) = 0
      rw [← mul_nsmul, ← pow_succ]
      exact x.property⟩
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp }

theorem successive_kernel_exact (p k : ℕ) (x : layer G (p^(k+1))) :
    x ∈ (successiveMap G p k).ker ↔ p^k • x.val = 0 := by
  constructor
  · intro h
    have hh : successiveMap G p k x = 0 := h
    exact congrArg (fun z : layer G p => z.val) hh
  · intro h
    change successiveMap G p k x = 0
    exact Subtype.ext h

noncomputable def successiveQuotientEmbedding (p k : ℕ) :
    (layer G (p^(k+1)) ⧸ (successiveMap G p k).ker) ↪ layer G p :=
  ⟨fun x => (QuotientAddGroup.quotientKerEquivRange (successiveMap G p k) x).val,
    fun x y h => (QuotientAddGroup.quotientKerEquivRange (successiveMap G p k)).injective
      (Subtype.ext h)⟩

theorem successive_quotient_card_le (p k : ℕ) (hf : Finite (layer G p)) :
    Nat.card (layer G (p^(k+1)) ⧸ (successiveMap G p k).ker) ≤ Nat.card (layer G p) := by
  letI : Finite (layer G p) := hf
  exact Nat.card_le_card_of_injective _ (successiveQuotientEmbedding G p k).injective

/-- A finite primary decomposition with explicit prime powers gives a
global annihilator by their exact product. -/
theorem annihilator_of_primary_sum (S : Finset ℕ) (e : ℕ → ℕ) (x : ℕ → G)
    (hx : ∀ p ∈ S, p^(e p) • x p = 0) :
    (∏ p ∈ S, p^(e p)) • (∑ p ∈ S, x p) = 0 := by
  classical
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (f := fun q => q^(e q)) hp
  rw [hk, mul_nsmul, hx p hp, nsmul_zero]

open ATK.BSDRefinada

/-- The exact p^(e_p d_p) cardinal budget, from an actual annihilator
and finite, bounded p-torsion layers at its prime support. -/
theorem sha_card_le_prime_power_budget (E : WeierstrassCurve ℚ) {M : ℕ} (hM : 0<M)
    (hkill : ∀ a : sha E, M • a = 0) (d : ℕ → ℕ)
    (hpFinite : ∀ p ∈ M.factorization.support, Finite {a : sha E // p • a = 0})
    (hpBound : ∀ p ∈ M.factorization.support, Nat.card {a : sha E // p • a = 0} ≤ p ^ d p) :
    Nat.card (sha E) ≤ ∏ p ∈ M.factorization.support, p^(M.factorization p * d p) := by
  apply (sha_card_le_factorization E hM hkill hpFinite).trans
  apply Finset.prod_le_prod'
  intro p hp
  calc
    (Nat.card {a : sha E // p • a = 0})^(M.factorization p) ≤ (p^d p)^(M.factorization p) :=
      Nat.pow_le_pow_left (hpBound p hp) _
    _ = p^(M.factorization p * d p) := by rw [← pow_mul, Nat.mul_comm (d p)]

#print axioms successive_kernel_exact
#print axioms successiveQuotientEmbedding
#print axioms successive_quotient_card_le
#print axioms annihilator_of_primary_sum
#print axioms sha_card_le_prime_power_budget
end ATK.BSDShaPrimaryQuotients
