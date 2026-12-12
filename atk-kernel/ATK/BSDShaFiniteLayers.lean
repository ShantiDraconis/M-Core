import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.CompleteLattice.Finset
import ATK.BSDRefinada

/-!
# Finiteness from bounded primary torsion layers

Formalizes the finite-layer step used in the historical GRH–BSD transport.
The arithmetic bounds and any comparison with the actual Sha group are not
assumed to be theorems of this file.
-/
namespace ATK.BSDShaFiniteLayers

private theorem put_family_in_one_layer {A I : Type*} [Fintype I]
    (S : ℕ → Set A) (mono : Monotone S) (cover : ∀ a, ∃ k, a ∈ S k)
    (f : I → A) : ∃ k, ∀ i, f i ∈ S k := by
  classical
  choose k hk using fun i : I => cover (f i)
  refine ⟨Finset.univ.sup k, fun i => mono (Finset.le_sup (Finset.mem_univ i)) (hk i)⟩

/-- A monotone exhaustion by uniformly bounded finite sets stabilizes at the whole type. -/
theorem finite_of_bounded_exhaustion {A : Type*} (S : ℕ → Set A)
    (mono : Monotone S) (cover : ∀ a, ∃ k, a ∈ S k) (B : ℕ)
    (finiteLayer : ∀ k, Finite (S k)) (cardLayer : ∀ k, Nat.card (S k) ≤ B) :
    Finite A ∧ Nat.card A ≤ B ∧ ∃ k, S k = Set.univ := by
  classical
  have hF : Finite A := by
    by_contra h
    let _ : Infinite A := not_finite_iff_infinite.mp h
    let f : Fin (B + 1) ↪ A := (Fin.valEmbedding).trans (Infinite.natEmbedding A)
    obtain ⟨k, hk⟩ := put_family_in_one_layer S mono cover f
    let e (i : Fin (B + 1)) : S k := ⟨f i, hk i⟩
    let _ : Finite (S k) := finiteLayer k
    have he : Function.Injective e := fun _ _ hxy => f.injective (congrArg Subtype.val hxy)
    have hle := (Nat.card_le_card_of_injective e he).trans (cardLayer k)
    simp at hle
  let _ : Finite A := hF
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨k, hk⟩ := put_family_in_one_layer S mono cover (fun a : A => a)
  let _ : Finite (S k) := finiteLayer k
  let e (a : A) : S k := ⟨a, hk a⟩
  have he : Function.Injective e := fun _ _ hxy => congrArg Subtype.val hxy
  refine ⟨hF, (Nat.card_le_card_of_injective e he).trans (cardLayer k), k, ?_⟩
  exact Set.eq_univ_of_forall hk

/-- Uniform bounds on p-power torsion layers imply finiteness of a p-primary group. -/
theorem finite_primary_of_bounded_layers {A : Type*} [AddMonoid A] (p B : ℕ)
    (primary : ∀ a : A, ∃ k : ℕ, p ^ k • a = 0)
    (finiteLayer : ∀ k : ℕ, Finite {a : A // p ^ k • a = 0})
    (cardLayer : ∀ k : ℕ, Nat.card {a : A // p ^ k • a = 0} ≤ B) :
    Finite A ∧ Nat.card A ≤ B ∧ ∃ k : ℕ, ∀ a : A, p ^ k • a = 0 := by
  let S (k : ℕ) : Set A := {a | p ^ k • a = 0}
  have hmono : Monotone S := by
    intro i j hij a ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    change p ^ i • a = 0 at ha
    change p ^ (i + d) • a = 0
    rw [pow_add, mul_nsmul, ha, nsmul_zero]
  obtain ⟨hf, hb, k, hk⟩ := finite_of_bounded_exhaustion S hmono primary B finiteLayer cardLayer
  refine ⟨hf, hb, k, ?_⟩
  intro a
  have ha : a ∈ S k := by rw [hk]; trivial
  exact ha

private theorem annihilate_of_dvd {A : Type*} [AddMonoid A] {a : A}
    {m n : ℕ} (hd : m ∣ n) (ha : m • a = 0) : n • a = 0 := by
  obtain ⟨k, rfl⟩ := hd
  rw [mul_nsmul, ha, nsmul_zero]

/-- Uniform finite torsion layers at all positive integers suffice for the whole torsion group. -/
theorem finite_torsion_of_bounded_layers {A : Type*} [AddMonoid A] (B : ℕ)
    (torsion : ∀ a : A, ∃ m : ℕ, 0 < m ∧ m • a = 0)
    (finiteLayer : ∀ m : ℕ, 0 < m → Finite {a : A // m • a = 0})
    (cardLayer : ∀ m : ℕ, 0 < m → Nat.card {a : A // m • a = 0} ≤ B) :
    Finite A ∧ Nat.card A ≤ B := by
  let S (k : ℕ) : Set A := {a | k.factorial • a = 0}
  have mono : Monotone S := fun _ _ hij _ ha =>
    annihilate_of_dvd (Nat.factorial_dvd_factorial hij) ha
  have cover (a : A) : ∃ k, a ∈ S k := by
    obtain ⟨m, hm, ha⟩ := torsion a
    exact ⟨m, annihilate_of_dvd (Nat.dvd_factorial hm le_rfl) ha⟩
  obtain ⟨hf, hb, _⟩ := finite_of_bounded_exhaustion S mono cover B
    (fun k => finiteLayer k.factorial (Nat.factorial_pos k))
    (fun k => cardLayer k.factorial (Nat.factorial_pos k))
  exact ⟨hf, hb⟩

/-- A sufficient, still conditional finiteness criterion for the actual Sha type used in O7. -/
theorem sha_finite_of_bounded_layers (E : WeierstrassCurve ℚ) (B : ℕ)
    (torsion : ∀ a : ATK.BSDRefinada.sha E, ∃ m : ℕ, 0 < m ∧ m • a = 0)
    (finiteLayer : ∀ m : ℕ, 0 < m → Finite {a : ATK.BSDRefinada.sha E // m • a = 0})
    (cardLayer : ∀ m : ℕ, 0 < m → Nat.card {a : ATK.BSDRefinada.sha E // m • a = 0} ≤ B) :
    Finite (ATK.BSDRefinada.sha E) ∧ Nat.card (ATK.BSDRefinada.sha E) ≤ B :=
  finite_torsion_of_bounded_layers B torsion finiteLayer cardLayer

end ATK.BSDShaFiniteLayers

#print axioms ATK.BSDShaFiniteLayers.finite_of_bounded_exhaustion
#print axioms ATK.BSDShaFiniteLayers.finite_primary_of_bounded_layers
#print axioms ATK.BSDShaFiniteLayers.finite_torsion_of_bounded_layers
#print axioms ATK.BSDShaFiniteLayers.sha_finite_of_bounded_layers
