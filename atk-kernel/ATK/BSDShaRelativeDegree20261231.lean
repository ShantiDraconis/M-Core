import ATK.BSDEllipticCoboundaryContinuity20261230
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.FieldTheory.Galois.Infinite

/-! A direct arithmetic period bound for actual Sha: every finite extension
over which a relative coboundary is realized contributes its actual degree
as an annihilator. Unlike the earlier finite-range argument, the bound has
arithmetic provenance, is independent of choice of representative, and
applies even to a nonnormal finite extension. -/
namespace ATK.BSDShaRelativeDegree
open Field Classical WeierstrassCurve
open ATK.BSDRefinada ATK.BSDEllipticCoboundaryContinuity
open scoped BigOperators

/-- Direct coset averaging on the actual absolute Galois group. -/
theorem degree_kills_relative_cocycle (E : WeierstrassCurve ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L]
    (f : cociclos E) (Q : PontosBar E ℚ)
    (hQ : ∀ σ ∈ L.fixingSubgroup,
      (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q - Q) :
    (Module.finrank ℚ L) • f ∈ cobordos E := by
  classical
  let G := absoluteGaloisGroup ℚ
  let P := PontosBar E ℚ
  let H : Subgroup G := L.fixingSubgroup
  obtain ⟨b, hb⟩ := continuous_coboundary E Q
  let g : cociclos E := f-b
  let F : G → P := g
  have hg (σ τ : G) : F (σ*τ) = F σ + acao E σ (F τ) := g.property.2 σ τ
  have hzero (σ : G) (hσ : σ ∈ H) : F σ = 0 := by
    change (f : G → P) σ - (b : G → P) σ = 0
    rw [hQ σ hσ, hb, sub_self]
  have hrel (σ τ : G) (h : QuotientGroup.leftRel H σ τ) : F σ = F τ := by
    have hmem : σ⁻¹ * τ ∈ H := QuotientGroup.leftRel_apply.mp h
    have he : F (σ * (σ⁻¹ * τ)) = F σ := by rw [hg, hzero _ hmem, map_zero, add_zero]
    simpa only [mul_inv_cancel_left] using he.symm
  let A : G ⧸ H → P := Quotient.lift F hrel
  have hA (σ : G) (q : G ⧸ H) : A (σ • q) = F σ + acao E σ (A q) := by
    induction q using Quotient.inductionOn with
    | h τ => exact hg σ τ
  have hidx : H.index = Module.finrank ℚ L := (IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure ℚ) L).symm
  have hfin : Finite (G ⧸ H) := by
    apply Subgroup.index_ne_zero_iff_finite.mp
    rw [hidx]
    exact Module.finrank_pos.ne'
  letI : Finite (G ⧸ H) := hfin
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hcard : Fintype.card (G ⧸ H) = Module.finrank ℚ L := by
    rw [Fintype.card_eq_nat_card]
    exact hidx
  let s : P := ∑ q : G ⧸ H, A q
  have hsum (σ : G) : (Module.finrank ℚ L) • F σ = acao E σ (-s) - -s := by
    let e : (G ⧸ H) ≃ (G ⧸ H) := MulAction.toPerm σ
    have he : (∑ q : G ⧸ H, A (e q)) = s := Equiv.sum_comp e A
    change (∑ q : G ⧸ H, A (σ • q)) = s at he
    simp_rw [hA σ] at he
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, ← map_sum] at he
    change (Module.finrank ℚ L) • F σ + acao E σ s = s at he
    rw [map_neg]
    exact (eq_sub_of_add_eq he).trans (by abel)
  refine ⟨(Module.finrank ℚ L) • Q - s, ?_⟩
  intro σ
  change (Module.finrank ℚ L) • ((f : G → P) σ) = _
  calc
    (Module.finrank ℚ L) • ((f : G → P) σ) =
      (Module.finrank ℚ L) • F σ + (Module.finrank ℚ L) • ((b : G → P) σ) := by
        change _ = (Module.finrank ℚ L) • (((f : G → P) σ)-((b : G → P) σ)) + _
        rw [nsmul_sub]
        abel
    _ = (acao E σ (-s) - -s) + (Module.finrank ℚ L) • (acao E σ Q - Q) := by rw [hsum, hb]
    _ = acao E σ ((Module.finrank ℚ L) • Q - s) - ((Module.finrank ℚ L) • Q - s) := by
      rw [map_sub, map_nsmul, map_neg, nsmul_sub]
      abel

/-- The actual class in H¹ is killed by the independently given extension degree. -/
theorem degree_kills_relative_class (E : WeierstrassCurve ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L]
    (f : cociclos E) (Q : PontosBar E ℚ)
    (hQ : ∀ σ ∈ L.fixingSubgroup,
      (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q - Q) :
    (Module.finrank ℚ L) • (QuotientAddGroup.mk' (cobordos E) f) = 0 := by
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff (N := cobordos E) _).mpr
    (degree_kills_relative_cocycle E L f Q hQ)

/-- The period of a genuine Sha class divides the degree of each finite
extension which splits its representative. No assumption on Sha finiteness. -/
theorem sha_order_dvd_splitting_degree (E : WeierstrassCurve ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L]
    (a : sha E) (f : cociclos E)
    (hf : QuotientAddGroup.mk' (cobordos E) f = a.val) (Q : PontosBar E ℚ)
    (hQ : ∀ σ ∈ L.fixingSubgroup,
      (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q - Q) :
    addOrderOf a ∣ Module.finrank ℚ L := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  apply Subtype.ext
  change (Module.finrank ℚ L) • a.val = 0
  rw [← hf]
  exact degree_kills_relative_class E L f Q hQ

/-- Actual prime-order elements cannot be split by any extension of degree
smaller than that prime. This rules out bounded-degree splitting probes as
an argument for discarding large primes without an extra arithmetic result. -/
theorem no_small_splitting_field_for_prime_order (E : WeierstrassCurve ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L]
    (a : sha E) (p : ℕ) (ha : addOrderOf a = p)
    (hsmall : Module.finrank ℚ L < p) :
    ¬ ∃ (f : cociclos E) (Q : PontosBar E ℚ),
      QuotientAddGroup.mk' (cobordos E) f = a.val ∧
      ∀ σ ∈ L.fixingSubgroup,
        (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q - Q := by
  rintro ⟨f, Q, hf, hQ⟩
  have hd := sha_order_dvd_splitting_degree E L a f hf Q hQ
  rw [ha] at hd
  exact (not_le_of_gt hsmall) (Nat.le_of_dvd Module.finrank_pos hd)

/-- Two splitting fields with coprime degrees annihilate the original class,
even if neither is normal. There is no assumption of global Sha finiteness. -/
theorem sha_eq_zero_of_coprime_splitting_degrees (E : WeierstrassCurve ℚ)
    (L M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ L] [FiniteDimensional ℚ M]
    (a : sha E) (f g : cociclos E)
    (hf : QuotientAddGroup.mk' (cobordos E) f = a.val)
    (hg : QuotientAddGroup.mk' (cobordos E) g = a.val) (Q R : PontosBar E ℚ)
    (hQ : ∀ σ ∈ L.fixingSubgroup,
      (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q - Q)
    (hR : ∀ σ ∈ M.fixingSubgroup,
      (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ R - R)
    (hc : Nat.Coprime (Module.finrank ℚ L) (Module.finrank ℚ M)) : a = 0 := by
  have hL := sha_order_dvd_splitting_degree E L a f hf Q hQ
  have hM := sha_order_dvd_splitting_degree E M a g hg R hR
  have h1 : addOrderOf a ∣ 1 := by
    have h := Nat.dvd_gcd hL hM
    simpa only [show Nat.gcd (Module.finrank ℚ L) (Module.finrank ℚ M) = 1 from hc] using h
  have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp h1
  simpa using hz

/-- If a genuine class has order p^k, its splitting extension has degree
divisible by that exact prime power. This is an arithmetic obstruction to
uniformly bounded splitting degrees along a coherent primary tower. -/
theorem prime_power_splitting_degree (E : WeierstrassCurve ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L]
    (a : sha E) (p k : ℕ) (ha : addOrderOf a = p^k) (f : cociclos E)
    (hf : QuotientAddGroup.mk' (cobordos E) f = a.val) (Q : PontosBar E ℚ)
    (hQ : ∀ σ ∈ L.fixingSubgroup,
      (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q - Q) :
    p^k ∣ Module.finrank ℚ L ∧ p^k ≤ Module.finrank ℚ L := by
  have hd := sha_order_dvd_splitting_degree E L a f hf Q hQ
  rw [ha] at hd
  exact ⟨hd,Nat.le_of_dvd Module.finrank_pos hd⟩

set_option pp.fullNames true
#print axioms degree_kills_relative_cocycle
#print axioms degree_kills_relative_class
#print axioms sha_order_dvd_splitting_degree
#print axioms no_small_splitting_field_for_prime_order
#print axioms sha_eq_zero_of_coprime_splitting_degrees
#print axioms prime_power_splitting_degree
end ATK.BSDShaRelativeDegree
