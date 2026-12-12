import ATK.BSDShaFiniteLayers
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# From finite primary support and finite components to finiteness of Sha

This uses the actual primary decomposition over ℤ. The arithmetic inputs
(torsion, finite support and the bounds on the prime-power layers) remain explicit.
-/

namespace ATK.BSDShaPrimaryTransport

open IsDedekindDomain
open scoped DirectSum nonZeroDivisors

private noncomputable def primeAt (v : HeightOneSpectrum ℤ) : ℕ :=
  (Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes).val

private theorem primeAt_prime (v : HeightOneSpectrum ℤ) : (primeAt v).Prime :=
  (Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes).property

private theorem primeAt_injective : Function.Injective primeAt :=
  fun _ _ h => Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)

private theorem span_primeAt (v : HeightOneSpectrum ℤ) :
    Ideal.span {(primeAt v : ℤ)} = v.asIdeal := by
  have h : Rat.IsIntegralClosure.intEquiv ℤ = RingEquiv.refl ℤ := by
    ext n
    simp
  change Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)} = v.asIdeal
  have e := Rat.HeightOneSpectrum.span_natGenerator v
  rw [h] at e
  change Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)} =
    Ideal.map (RingHom.id ℤ) v.asIdeal at e
  simpa only [Ideal.map_id] using e

private theorem mem_primary_iff {A : Type*} [AddCommGroup A] (v : HeightOneSpectrum ℤ) (a : A) :
    a ∈ Ideal.primaryComponent A v.asIdeal ↔ ∃ k : ℕ, primeAt v ^ k • a = 0 := by
  rw [Ideal.primaryComponent_mem, ← span_primeAt v]
  simp only [Ideal.span_singleton_pow, Submodule.torsionBySet_span_singleton_eq,
    Submodule.mem_torsionBy_iff, ← Int.natCast_pow, natCast_zsmul]

/-- Finite support and finite primary components imply finiteness of a torsion group. -/
theorem finite_of_finite_primary_support {A : Type*} [AddCommGroup A] (S : Finset ℕ)
    (torsion : ∀ a : A, ∃ m : ℕ, 0 < m ∧ m • a = 0)
    (bounded : ∀ p ∈ S, p.Prime → Finite { a : A // ∃ k : ℕ, p ^ k • a = 0 })
    (outside : ∀ p : ℕ, p.Prime → p ∉ S → ∀ a : A, (∃ k : ℕ, p ^ k • a = 0) → a = 0) :
    Finite A := by
  classical
  let P (v : HeightOneSpectrum ℤ) := Ideal.primaryComponent A v.asIdeal
  have ht : Module.IsTorsion ℤ A := by
    intro a
    obtain ⟨m, hm, ha⟩ := torsion a
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    exact ⟨⟨m, mem_nonZeroDivisors_of_ne_zero hmz⟩, by simpa using ha⟩
  have hI : DirectSum.IsInternal P :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Ideal.iSupIndep_primaryComponent ℤ A) (Ideal.iSup_primaryComponent_eq_top ht)
  let I := { v : HeightOneSpectrum ℤ // P v ≠ ⊥ }
  have hIn (v : I) : primeAt v.val ∈ S := by
    by_contra h
    apply v.property
    apply le_antisymm _ bot_le
    intro a ha
    exact (Submodule.mem_bot ℤ).2 (outside _ (primeAt_prime v.val) h a
      ((mem_primary_iff v.val a).mp ha))
  let e (v : I) : ↥S := ⟨primeAt v.val, hIn v⟩
  let _ : Finite I := Finite.of_injective e (fun _ _ h =>
    Subtype.ext (primeAt_injective (congrArg (fun z : ↥S => z.val) h)))
  let _ (v : I) : Finite (P v.val) := by
    let _ : Finite { a : A // ∃ k : ℕ, primeAt v.val ^ k • a = 0 } :=
      bounded _ (hIn v) (primeAt_prime v.val)
    let f (a : P v.val) : { a : A // ∃ k : ℕ, primeAt v.val ^ k • a = 0 } :=
      ⟨a.val, (mem_primary_iff v.val a.val).mp a.property⟩
    exact Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : {a : A // ∃ k : ℕ, primeAt v.val ^ k • a = 0} => z.val) h))
  have hSI : DirectSum.IsInternal (fun v : I => P v.val) := DirectSum.isInternal_ne_bot_iff.mpr hI
  let _ : Finite (⨁ v : I, P v.val) :=
    Finite.of_injective (fun x : ⨁ v : I, P v.val => (fun v => x v))
      (fun _ _ h => DFinsupp.ext (congrFun h))
  exact Finite.of_surjective (DirectSum.coeAddMonoidHom (fun v : I => P v.val)) hSI.surjective

/-- When local bounds actually apply to the genuine Sha layers, the finite
support supplied by one integer is enough to finish the finiteness part of O7. -/
theorem sha_finite_of_primary_bounds (E : WeierstrassCurve ℚ) (S : Finset ℕ) (B : ℕ → ℕ)
    (torsion : ∀ a : ATK.BSDRefinada.sha E, ∃ m : ℕ, 0 < m ∧ m • a = 0)
    (layersFinite : ∀ p ∈ S, p.Prime → ∀ k : ℕ, Finite {a : ATK.BSDRefinada.sha E // p ^ k • a = 0})
    (layersBound : ∀ p ∈ S, p.Prime → ∀ k : ℕ, Nat.card {a : ATK.BSDRefinada.sha E // p ^ k • a = 0} ≤ B p)
    (outside : ∀ p : ℕ, p.Prime → p ∉ S → ∀ a : ATK.BSDRefinada.sha E,
      (∃ k : ℕ, p ^ k • a = 0) → a = 0) :
    Finite (ATK.BSDRefinada.sha E) := by
  classical
  apply finite_of_finite_primary_support S torsion _ outside
  intro p hp hprime
  let A : Type := ↥(ATK.BSDRefinada.sha E)
  let _ : AddCommGroup A := inferInstanceAs (AddCommGroup ↥(ATK.BSDRefinada.sha E))
  let V := {a : A // ∃ k : ℕ, p ^ k • a = 0}
  have key (v : HeightOneSpectrum ℤ) (hv : primeAt v = p) : Finite V := by
    let P := Ideal.primaryComponent A v.asIdeal
    let e : V ≃ P := Equiv.subtypeEquivRight (fun a => by
      change (∃ k : ℕ, p ^ k • a = 0) ↔ a ∈ Ideal.primaryComponent A v.asIdeal
      rw [mem_primary_iff, hv])
    have hpt (a : P) : ∃ k : ℕ, p ^ k • a = 0 := by
      have h := (mem_primary_iff v a.val).mp a.property
      rw [hv] at h
      obtain ⟨k, hk⟩ := h
      exact ⟨k, Subtype.ext hk⟩
    let f (k : ℕ) : {a : P // p ^ k • a = 0} → {a : A // p ^ k • a = 0} :=
      fun a => ⟨a.val.val, congrArg Subtype.val a.property⟩
    have hinj (k : ℕ) : Function.Injective (f k) :=
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : {a : A // p ^ k • a = 0} => z.val) h))
    have hf (k : ℕ) : Finite {a : P // p ^ k • a = 0} := by
      let _ := layersFinite p hp hprime k
      exact Finite.of_injective (f k) (hinj k)
    have hb (k : ℕ) : Nat.card {a : P // p ^ k • a = 0} ≤ B p := by
      let _ := layersFinite p hp hprime k
      exact (Nat.card_le_card_of_injective (f k) (hinj k)).trans (layersBound p hp hprime k)
    let _ : Finite P :=
      (ATK.BSDShaFiniteLayers.finite_primary_of_bounded_layers p (B p) hpt hf hb).1
    exact Finite.of_injective e e.injective
  exact key (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hprime⟩)
    (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hprime⟩))

/-- The support can be extracted from one numerical bound. A cardinal bound
    of one at primes outside the support forces those layers to be zero. -/
theorem sha_finite_of_factorization_bound (E : WeierstrassCurve ℚ) (X : ℕ)
    (torsion : ∀ a : ATK.BSDRefinada.sha E, ∃ m : ℕ, 0 < m ∧ m • a = 0)
    (layersFinite : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      Finite {a : ATK.BSDRefinada.sha E // p ^ k • a = 0})
    (layersBound : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      Nat.card {a : ATK.BSDRefinada.sha E // p ^ k • a = 0} ≤ p ^ X.factorization p) :
    Finite (ATK.BSDRefinada.sha E) := by
  classical
  apply sha_finite_of_primary_bounds E X.factorization.support (fun p => p ^ X.factorization p)
    torsion (fun p _ hp => layersFinite p hp) (fun p _ hp => layersBound p hp)
  intro p hp hps a hpa
  obtain ⟨k, hk⟩ := hpa
  let Layer := {b : ATK.BSDRefinada.sha E // p ^ k • b = 0}
  let _ : Finite Layer := layersFinite p hp k
  let _ : Fintype Layer := Fintype.ofFinite Layer
  have hz : X.factorization p = 0 := Finsupp.notMem_support_iff.mp hps
  have hcard : Fintype.card Layer ≤ 1 := by
    rw [← Nat.card_eq_fintype_card]
    simpa [Layer, hz] using layersBound p hp k
  let _ : Subsingleton Layer := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact congrArg (fun b : Layer => b.val)
    (Subsingleton.elim (⟨a, hk⟩ : Layer) ⟨0, nsmul_zero _⟩)

end ATK.BSDShaPrimaryTransport

#print axioms ATK.BSDShaPrimaryTransport.finite_of_finite_primary_support
#print axioms ATK.BSDShaPrimaryTransport.sha_finite_of_primary_bounds
#print axioms ATK.BSDShaPrimaryTransport.sha_finite_of_factorization_bound
