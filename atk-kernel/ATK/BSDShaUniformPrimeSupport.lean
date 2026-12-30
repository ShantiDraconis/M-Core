import ATK.FiniteTorsionLayers
import ATK.BSDShaTorsion
namespace ATK.BSDShaUniformPrimeSupport

open ATK.FiniteTorsionLayers
open Field Classical

theorem finite_iff_uniform_supported_layers (G : Type*) [AddCommGroup G] :
    Finite G ↔ ∃ n : ℕ, 0 < n ∧ (∀ a : G, n • a = 0) ∧
      (∀ p : ℕ, p.Prime → p ∣ n → Finite (layer G p)) := by
  constructor
  · intro h
    obtain ⟨⟨n,hn,he⟩,hp⟩ := (finite_iff_uniform_exponent_prime_layers G).mp h
    exact ⟨n,hn,he,fun p hprime _ => hp p hprime⟩
  · rintro ⟨n,hn,he,hp⟩
    apply (finite_iff_uniform_exponent_prime_layers G).mpr
    refine ⟨⟨n,hn,he⟩,fun p hprime => ?_⟩
    by_cases hdvd : p ∣ n
    · exact hp p hprime hdvd
    · have hc : n.Coprime p := (hprime.coprime_iff_not_dvd.mpr hdvd).symm
      have hz (x : layer G p) : x.val = 0 :=
        primary_support_of_uniform_exponent G (k:=1) hc he x.val (by simpa only [pow_one] using (show p • x.val = 0 from x.property))
      letI : Subsingleton (layer G p) := ⟨fun x y =>
        Subtype.ext ((hz x).trans (hz y).symm)⟩
      infer_instance

open ATK.BSDRefinada

/-- The genuine Sha group. Its finiteness is reduced to one uniform
annihilator and finite p-torsion only at prime divisors of that annihilator.
Neither of these residual producers is assumed to be available. -/
theorem sha_finite_iff_uniform_supported_layers (E : WeierstrassCurve ℚ) :
    Finite (sha E) ↔ ∃ n : ℕ, 0 < n ∧ (∀ a : sha E, n • a = 0) ∧
      (∀ p : ℕ, p.Prime → p ∣ n → Finite {a : sha E // p • a = 0}) := by
  classical
  exact finite_iff_uniform_supported_layers (sha E)

/-- If finiteness of every prime layer is supplied by the actual Kummer/Selmer
route, the only remaining independent arithmetic condition here is a uniform
annihilator. This is a conditional bridge, not a proof of BSD. -/
theorem sha_finite_iff_uniform_exponent_of_prime_layers (E : WeierstrassCurve ℚ)
    (hp : ∀ p : ℕ, p.Prime → Finite {a : sha E // p • a = 0}) :
    Finite (sha E) ↔ ∃ n : ℕ, 0 < n ∧ ∀ a : sha E, n • a = 0 := by
  constructor
  · intro h
    obtain ⟨n,hn,he,_⟩ := (sha_finite_iff_uniform_supported_layers E).mp h
    exact ⟨n,hn,he⟩
  · rintro ⟨n,hn,he⟩
    exact (sha_finite_iff_uniform_supported_layers E).mpr ⟨n,hn,he,fun p hprime _ => hp p hprime⟩

#print axioms finite_iff_uniform_supported_layers
#print axioms sha_finite_iff_uniform_supported_layers
#print axioms sha_finite_iff_uniform_exponent_of_prime_layers
end ATK.BSDShaUniformPrimeSupport
