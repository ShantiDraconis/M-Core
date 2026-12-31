import ATK.BSDGZKTrace
import ATK.BSDQuadraticAntiPoint20261231
import Mathlib.RingTheory.Localization.BaseChange

/-! Replay original B6 pointwise consumer with a genuine geometric signed
point, using the actual degree-two extension (not an assumed enumeration).
The arithmetic rank-one bound and a non-torsion signed point are still
mathematical obligations; this is not a formal proof of GZK. -/
namespace ATK.BSDGZKActualSignedConsumer
open ATK.BSDGZKTrace ATK.BSDQuadraticAntiPoint
open WeierstrassCurve WeierstrassCurve.Affine
open scoped TensorProduct nonZeroDivisors

/-- Exactly detect a non-torsion point in the actual rationalized group.
This is a localization identity, not a hypothesis on the rank. -/
theorem rationalized_point_nonzero_iff {A : Type*} [AddCommGroup A] (P : A) :
    ((1 : ℚ) ⊗ₜ[ℤ] P) ≠ 0 ↔ ∀ n : ℤ, n ≠ 0 → n • P ≠ 0 := by
  have h := IsLocalizedModule.eq_zero_iff (ℤ⁰) (TensorProduct.mk ℤ ℚ A 1) (m := P)
  change ((1 : ℚ) ⊗ₜ[ℤ] P) = 0 ↔ ∃ s : ℤ⁰, s • P = 0 at h
  constructor
  · intro hn n hne hkill
    apply hn
    exact h.mpr ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩, hkill⟩
  · intro hn hz
    obtain ⟨s, hs⟩ := h.mp hz
    exact hn s.val (mem_nonZeroDivisors_iff_ne_zero.mp s.property) hs

theorem b6_case_of_actual_signed_point (E : ATK.LigacaoBSD.CurvaQ)
    {F : ℂ → ℂ} (hF : ATK.LigacaoBSD.Continuacao E.1 F)
    (K : Type*) [Field K] [Algebra ℚ K] [DecidableEq K]
    [FiniteDimensional ℚ K] [CharZero K]
    (hdeg : Module.finrank ℚ K = 2)
    (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1)
    (hr : Module.finrank ℚ (RatPoints (E.1.baseChange K).toAffine.Point) = 1)
    (P : (E.1.baseChange K).toAffine.Point)
    (hP : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0)
    (ha : (analyticOrderAt F 1).toNat ≤ 1)
    (hsgn : Point.map (W' := E.1) σ.toAlgHom P =
      if (analyticOrderAt F 1).toNat = 0 then -P else P) :
    ATK.BSDRefinada.modeloCompleto.rank E = ATK.BSDRefinada.modeloCompleto.analyticRank E := by
  letI : Algebra.IsQuadraticExtension ℚ K := ⟨hdeg⟩
  letI : IsGalois ℚ K := inferInstance
  obtain ⟨τ, u, d, hτ, hg, hu, htu, hd, hns⟩ :=
    quadratic_sign_parameter (K:=K) hdeg
  have he : σ = τ := (hg σ).resolve_left hσ
  have hg' : ∀ ρ : K ≃ₐ[ℚ] K, ρ = 1 ∨ ρ = σ := by simpa only [he] using hg
  apply b6_case_of_continued_quadratic_line E hF K σ hg' hr _ ((rationalized_point_nonzero_iff P).mpr hP) ha
  rw [ratMap_tmul, hsgn]
  split_ifs <;> first | rfl | exact TensorProduct.tmul_neg _ _

#print axioms rationalized_point_nonzero_iff
#print axioms b6_case_of_actual_signed_point
end ATK.BSDGZKActualSignedConsumer
