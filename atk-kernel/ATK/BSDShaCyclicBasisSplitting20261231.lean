import ATK.BSDShaFiniteLayerSplittingField20261231
import ATK.BSDShaSmallSplittingArithmetic20261231
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Every finite Sha layer has a single splitting extension with degree at
most the square of its cardinality. Use actual cyclic basis, not all its
elements. The proof works for every positive n. -/
namespace ATK.BSDShaCyclicBasisSplitting
set_option maxHeartbeats 1000000
open Classical Field WeierstrassCurve
open ATK.BSDRefinada ATK.BSDShaFiniteLayerSplittingField
open ATK.BSDShaSmallSplittingArithmetic ATK.BSDEllipticSelmerUnconditional
open ATK.FiniteTorsionLayers ATK.BSDEllipticSelmerQuotient ATK.LigacaoBSD
open scoped BigOperators

theorem finite_subgroup_common_field_quadratic (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : AddSubgroup (sha E)) [Finite A] :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ L ∧ Module.finrank ℚ L ≤ (Nat.card A)^2 ∧
      ∀ a : sha E, a ∈ A → ∃ f : cociclos E,
        QuotientAddGroup.mk' (cobordos E) f = a.val ∧
        ∀ σ ∈ L.fixingSubgroup,
          (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0 := by
  classical
  obtain ⟨I,hI,m,hm,⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  letI : Fintype I := hI
  letI (i : I) : NeZero (m i) := ⟨by have := hm i; omega⟩
  let e : A ≃+ ((i : I) → ZMod (m i)) := e₀.trans (DirectSum.addEquivProd _)
  let b (i : I) : A := e.symm (Pi.single i 1)
  have hkill (i : I) : m i • b i = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero]
    change m i • e (e.symm (Pi.single i 1)) = 0
    rw [AddEquiv.apply_symm_apply]
    funext j
    by_cases hij : i=j
    · subst j
      simp [nsmul_eq_mul]
    · simp [Pi.single_eq_of_ne (Ne.symm hij)]
  have hex (i : I) := exists_actual_small_unramified_splitting_field E (b i).val (m i)
    (by have := hm i; omega) (congrArg Subtype.val (hkill i))
  choose F f hF hdeg hclass hzero hunram using hex
  letI (i : I) : FiniteDimensional ℚ (F i) := hF i
  let L := ⨆ i : I, F i
  letI : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_iSup_of_finite
  refine ⟨L,inferInstance,?_,?_⟩
  · have hs := finrank_finset_sup_le_prod (Finset.univ : Finset I) F
    rw [Finset.sup_univ_eq_iSup] at hs
    have hcard : Nat.card A = ∏ i : I, m i := by
      rw [Nat.card_congr e.toEquiv,Nat.card_pi]
      simp only [Nat.card_zmod]
    change Module.finrank ℚ L ≤ (Nat.card A)^2
    rw [hcard]
    calc
      Module.finrank ℚ L ≤ ∏ i : I, Module.finrank ℚ (F i) := hs
      _ ≤ ∏ i : I, (m i)^2 := Finset.prod_le_prod' fun i _ => hdeg i
      _ = (∏ i : I, m i)^2 := by simp only [pow_two, Finset.prod_mul_distrib]
  · intro a ha
    let t : A := ⟨a,ha⟩
    let c (i : I) : ℕ := (e t i).val
    have hsum : ∑ i : I, c i • b i = t := by
      apply e.injective
      rw [map_sum]
      simp only [map_nsmul, b, AddEquiv.apply_symm_apply]
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp only [Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,mul_one,c,ZMod.natCast_zmod_val]
      · intro i _ hne
        simp [Pi.single_eq_of_ne hne.symm]
      · simp
    let g : cociclos E := ∑ i : I, c i • f i
    refine ⟨g,?_,?_⟩
    · let h : A →+ H1 E := (sha E).subtype.comp A.subtype
      change QuotientAddGroup.mk' (cobordos E) g = h t
      calc
        QuotientAddGroup.mk' (cobordos E) g = ∑ i : I, h (c i • b i) := by
          unfold g
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [map_nsmul,map_nsmul,hclass i]
            rfl
        _ = h t := by rw [← map_sum,hsum]
    · intro σ hσ
      let ev : cociclos E →+ PontosBar E ℚ :=
        { toFun := fun f => f.val σ, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change ev g = 0
      unfold g
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_nsmul]
      change c i • (f i : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0
      rw [hzero i σ (IntermediateField.fixingSubgroup_le (le_iSup F i) hσ),nsmul_zero]

/-- Specialization to the entire actual finite n-torsion layer, with no
finiteness premise on the ambient Sha. -/
theorem layer_common_field_quadratic (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ L ∧ Module.finrank ℚ L ≤ (Nat.card (layer (sha E) n))^2 ∧
      ∀ a : sha E, n • a = 0 → ∃ f : cociclos E,
        QuotientAddGroup.mk' (cobordos E) f = a.val ∧
        ∀ σ ∈ L.fixingSubgroup,
          (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0 := by
  letI : Finite (layer (sha E) n) := finite_sha_layer E n hn
  exact finite_subgroup_common_field_quadratic E (layer (sha E) n)

theorem layer_common_degree_quadratic (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ L ∧
      Module.finrank ℚ L ≤ (Nat.card (EllipticSelmer E n) /
        (n^(postoMW E).toNat * Nat.card (layer E.toAffine.Point n)))^2 ∧
      ∀ a : sha E, n • a = 0 → (Module.finrank ℚ L) • a = 0 := by
  obtain ⟨L,hL,hcard,hall⟩ := layer_common_field_quadratic E n hn
  rw [sha_layer_cardinality E n hn] at hcard
  refine ⟨L,hL,hcard,?_⟩
  intro a ha
  letI := hL
  obtain ⟨f,hf,hzero⟩ := hall a ha
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (ATK.BSDShaRelativeDegree.sha_order_dvd_splitting_degree E L a f hf 0
      (fun σ hσ => by simpa using hzero σ hσ))

/-- Exact primary-rank reading of the improved arithmetic bound. -/
theorem prime_common_field_rank_bound (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ L ∧
      Module.finrank ℚ L ≤ p^(2 * ATK.BSDEllipticUniversalTorsionCardinality.primeRank (sha E) p) ∧
      ∀ a : sha E, p • a = 0 → ∃ f : cociclos E,
        QuotientAddGroup.mk' (cobordos E) f = a.val ∧
        ∀ σ ∈ L.fixingSubgroup,
          (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0 := by
  obtain ⟨L,hL,hbound,hall⟩ := layer_common_field_quadratic E p hp.pos
  rw [ATK.BSDEllipticUniversalTorsionCardinality.card_prime_layer (sha E) p hp
    (finite_sha_layer E p hp.pos), ← pow_mul, Nat.mul_comm _ 2] at hbound
  exact ⟨L,hL,hbound,hall⟩

set_option pp.fullNames true
#print axioms finite_subgroup_common_field_quadratic
#print axioms layer_common_field_quadratic
#print axioms layer_common_degree_quadratic
#print axioms prime_common_field_rank_bound
end ATK.BSDShaCyclicBasisSplitting
