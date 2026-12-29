import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.Henselian

open scoped NumberField nonZeroDivisors
open FiniteDimensional NumberField
namespace ATK.HilbertTorsionReplay
variable {k : Type*} [Field k] [NumberField k] (p : ℕ) (hp : Nat.Prime p)
include hp in
lemma h_exists' : ∃ (h : ℕ) (ν : (𝓞 k)ˣ), IsPrimitiveRoot (ν : k) (p ^ h) ∧
    ∀ (ε : (𝓞 k)ˣ) (n : ℕ), ε ^ (p ^ n) = 1 → ∃ i, ν ^ i = ε := by
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  let H := Subgroup.toAddSubgroup.symm
    (Submodule.torsion' ℤ (Additive (𝓞 k)ˣ) (Submonoid.powers p)).toAddSubgroup
  have : H ≤ NumberField.Units.torsion k := by
    rintro x ⟨⟨_, i, rfl⟩, hnx : x ^ (p ^ i) = 1⟩
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ i, Fin.pos', hnx⟩
  obtain ⟨ν, hν⟩ := Subgroup.isCyclic_of_le this
  obtain ⟨⟨_, i, rfl⟩, hiν : (ν : (𝓞 k)ˣ) ^ (p ^ i) = 1⟩ := ν.prop
  obtain ⟨j, _, hj'⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hiν)
  refine ⟨j, ν, IsPrimitiveRoot.coe_coe_iff.mpr (hj' ▸ IsPrimitiveRoot.orderOf ν.1),
    fun ε n hn ↦ ?_⟩
  let _ : Fintype (Units.torsion k) := Fintype.ofFinite _
  have : Fintype H := Set.fintypeSubset (NumberField.Units.torsion k) this
  obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.mpr (hν ⟨ε, ⟨_, n, rfl⟩, hn⟩)
  exact ⟨i, congr_arg Subtype.val hi⟩


-- The source conclusion is not a missing hypothesis.
include hp in
theorem exact_cyclic_primary : ∃ (h : ℕ) (ν : (𝓞 k)ˣ), IsPrimitiveRoot (ν : k) (p ^ h) ∧
    ∀ (ε : (𝓞 k)ˣ) (n : ℕ), ε ^ (p ^ n) = 1 → ∃ i, ν ^ i = ε :=
  h_exists' p hp

#print axioms h_exists'
#print axioms exact_cyclic_primary
end ATK.HilbertTorsionReplay

