import ATK.BSDEllipticSelmerUnconditional20261230
import Mathlib.Data.Nat.GCD.BigOperators
open scoped BigOperators
open Classical
namespace ATK.LEGIShaExactPrimeSpectrum
open ATK.FiniteTorsionLayers ATK.BSDShaLayerDimensions
variable (G : Type*) [AddCommGroup G]

/-- LEGI complementary residual projections are actual arithmetic torsion
components. The sum and both components are preserved, not conflated. -/
def primarySum (a b : ℕ) : layer G a × layer G b →+ layer G (a*b) where
  toFun x := ⟨x.1.val+x.2.val, by
    change (a*b) • (x.1.val+x.2.val) = 0
    rw [nsmul_add]
    have ha : (a*b) • x.1.val=0 := by
      rw [mul_nsmul,show a • x.1.val=0 from x.1.property,nsmul_zero]
    have hb : (a*b) • x.2.val=0 := by
      rw [Nat.mul_comm,mul_nsmul,show b • x.2.val=0 from x.2.property,nsmul_zero]
    rw [ha,hb,add_zero]⟩
  map_zero' := by ext; simp
  map_add' x y := by
    apply Subtype.ext
    change (x.1.val+y.1.val)+(x.2.val+y.2.val)=
      (x.1.val+x.2.val)+(y.1.val+y.2.val)
    abel

theorem primarySum_injective (a b : ℕ) (hc : a.Coprime b) :
    Function.Injective (primarySum G a b) := by
  intro x y h
  have hxy : x.1.val+x.2.val=y.1.val+y.2.val := congrArg Subtype.val h
  have hdiff : x.1.val-y.1.val = y.2.val-x.2.val := by
    apply (sub_eq_sub_iff_add_eq_add).mpr
    simpa only [add_comm y.2.val y.1.val] using hxy
  have ha : a • (x.1.val-y.1.val)=0 := by
    rw [nsmul_sub,show a • x.1.val=0 from x.1.property,show a • y.1.val=0 from y.1.property,sub_self]
  have hb : b • (x.1.val-y.1.val)=0 := by
    rw [hdiff,nsmul_sub,show b • y.2.val=0 from y.2.property,show b • x.2.val=0 from x.2.property,sub_self]
  have hg : a.gcd b • (x.1.val-y.1.val)=0 := gcd_nsmul_eq_zero.mpr ⟨ha,hb⟩
  rw [hc.gcd_eq_one,one_nsmul] at hg
  have h₁ : x.1.val=y.1.val := sub_eq_zero.mp hg
  have h₂ : x.2.val=y.2.val := add_left_cancel (by rwa [h₁] at hxy)
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

/-- The inverse is constructed by Bézout, keeping the two primary
coordinates rather than merely bounding the cardinality. -/
theorem primarySum_surjective (a b : ℕ) (hc : a.Coprime b) :
    Function.Surjective (primarySum G a b) := by
  intro x
  let u : G := (Nat.gcdB a b) • (b • x.val)
  let v : G := (Nat.gcdA a b) • (a • x.val)
  have hkill : (a*b) • x.val=0 := x.property
  have hu : a • u=0 := by
    change a • (Nat.gcdB a b • (b • x.val))=0
    rw [← natCast_zsmul,←mul_zsmul,mul_comm, mul_zsmul,natCast_zsmul,←mul_nsmul,Nat.mul_comm b a,hkill,zsmul_zero]
  have hv : b • v=0 := by
    change b • (Nat.gcdA a b • (a • x.val))=0
    rw [← natCast_zsmul,←mul_zsmul,mul_comm,mul_zsmul,natCast_zsmul,←mul_nsmul,hkill,zsmul_zero]
  refine ⟨(⟨u,hu⟩,⟨v,hv⟩),Subtype.ext ?_⟩
  change u+v=x.val
  have hz := Nat.gcd_eq_gcd_ab a b
  rw [hc.gcd_eq_one] at hz
  change Nat.gcdB a b • (b • x.val) + Nat.gcdA a b • (a • x.val) = x.val
  rw [← natCast_zsmul,← natCast_zsmul,← mul_zsmul,← mul_zsmul,← add_zsmul]
  rw [mul_comm (Nat.gcdB a b),mul_comm (Nat.gcdA a b),add_comm,←hz,Int.natCast_one,one_zsmul]

noncomputable def primarySumEquiv (a b : ℕ) (hc : a.Coprime b) :
    layer G a × layer G b ≃+ layer G (a*b) :=
  AddEquiv.ofBijective (primarySum G a b) ⟨primarySum_injective G a b hc,primarySum_surjective G a b hc⟩

theorem card_coprime_layer_mul (a b : ℕ) (hc : a.Coprime b) :
    Nat.card (layer G (a*b)) = Nat.card (layer G a)*Nat.card (layer G b) := by
  rw [←Nat.card_prod]
  exact Nat.card_congr (primarySumEquiv G a b hc).symm.toEquiv

theorem card_pairwise_coprime_product {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hc : (S : Set ι).Pairwise (fun i j => (f i).Coprime (f j))) :
    Nat.card (layer G (∏ i ∈ S, f i)) = ∏ i ∈ S, Nat.card (layer G (f i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    letI : Unique (layer G 1) := ⟨⟨0⟩,fun x => Subtype.ext (by
      change x.val = (0:G)
      have hx : 1 • x.val = 0 := x.property
      simpa only [one_nsmul] using hx)⟩
    simp
  | @insert i S hi ih =>
    have hh : (f i).Coprime (∏ j ∈ S, f j) := Nat.Coprime.prod_right fun j hj =>
      hc (by simp) (by simp [hj]) (fun he => hi (he ▸ hj))
    rw [Finset.prod_insert hi,Finset.prod_insert hi,card_coprime_layer_mul G _ _ hh,
      ih (fun a ha b hb hne => hc (by simp [ha]) (by simp [hb]) hne)]

theorem exact_layer_prime_spectrum (n : ℕ) (hn : 0<n) :
    Nat.card (layer G n) = ∏ p ∈ n.factorization.support,
      Nat.card (layer G (p^(n.factorization p))) := by
  have hh : (n.factorization.support : Set ℕ).Pairwise
      (fun i j => (i^(n.factorization i)).Coprime (j^(n.factorization j))) := by
    intro i hi j hj hne
    have hip : i.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hi)
    have hjp : j.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hj)
    exact ((hip.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hip hjp).mp h))).pow_left _).pow_right _
  have h := card_pairwise_coprime_product G n.factorization.support (fun p => p^(n.factorization p)) hh
  have hnprod : (∏ p ∈ n.factorization.support, p^(n.factorization p)) = n := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [hnprod] at h
  exact h

open ATK.BSDRefinada ATK.BSDEllipticSelmerUnconditional
theorem sha_exact_prime_rank_product (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n) :
    Nat.card (layer (sha E) n) = ∏ p ∈ n.factorization.support,
      p^(∑ k ∈ Finset.range (n.factorization p), imageRank (sha E) p k) := by
  rw [exact_layer_prime_spectrum (sha E) n hn]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  exact card_layer_eq_pow_rank_sum (sha E) p (n.factorization p) hpr (finite_sha_layer E p hpr.pos)

#print axioms primarySum
#print axioms primarySum_injective
#print axioms primarySum_surjective
#print axioms primarySumEquiv
#print axioms card_coprime_layer_mul
#print axioms card_pairwise_coprime_product
#print axioms exact_layer_prime_spectrum
#print axioms sha_exact_prime_rank_product
end ATK.LEGIShaExactPrimeSpectrum
