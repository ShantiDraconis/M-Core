import ATK.FltRegular.NumberTheory.Hilbert92

/-! Historical row 728, exact preserved lemma almostHilbert92:
atk-math-core-public pin 48c72c4b0b99216f0844e90d0f4a650dd9bbb5f9,
imports/M-Core/atk-kernel/ATK/FltRegular/NumberTheory/Hilbert92.lean,
blob 81eb1c61d6d1ebb6828b2bbc3a6916840613d1b8. Current original declaration
body matches byte-for-byte. Its p≠2 is a domain guard, not a universal
claim about all primes. In the odd-prime lane, it is derived, not assumed twice. -/
namespace ATK.HistoricalHilbertGuard518
open scoped NumberField
open FiniteDimensional NumberField

theorem odd_prime_guard_exact {p : ℕ} (hp : p.Prime) : p≠2 ↔ Odd p :=
  ⟨hp.odd_of_ne_two, fun h he => (by decide : ¬Odd (2:ℕ)) (he ▸ h)⟩

theorem p_ne_two_not_universal : ¬ ∀ p : ℕ, p.Prime → p≠2 := by
  intro h
  exact h 2 (by decide) rfl

/-- Reproduce the actual original consumer over the unchanged field tower.
The earlier p≠2 hypothesis is supplied by a certified odd-prime condition. -/
theorem almostHilbert92_of_odd (p : ℕ) {K k : Type*} [Field K] [Field k]
    (hp : p.Prime) [Algebra k K] (hKL : Module.finrank k K=p)
    (σ : K ≃ₐ[k] K) (hσ : ∀ x : K ≃ₐ[k] K, x ∈ Subgroup.zpowers σ)
    [NumberField k] [NumberField K] [IsGalois k K] [IsUnramifiedAtInfinitePlaces k K]
    (ho : Odd p) : ∃ η : (𝓞 K)ˣ, Algebra.norm k (η : K) = 1 ∧
      ∀ ε : (𝓞 K)ˣ, (η : K) ≠ ε / (σ ε : K) :=
  almostHilbert92 p hp hKL σ hσ ((odd_prime_guard_exact hp).mpr ho)

#print axioms odd_prime_guard_exact
#print axioms p_ne_two_not_universal
#print axioms almostHilbert92_of_odd
end ATK.HistoricalHilbertGuard518
