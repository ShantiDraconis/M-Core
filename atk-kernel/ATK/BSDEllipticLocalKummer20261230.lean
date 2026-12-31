
import ATK.BSDEllipticUniversalKummer20261230
import Mathlib.FieldTheory.Galois.Infinite
open Field Classical WeierstrassCurve NumberField IsDedekindDomain HeightOneSpectrum
set_option maxHeartbeats 1000000
namespace ATK.BSDEllipticLocalKummer
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient

theorem fixed_geometric_points_are_local (E : WeierstrassCurve ℚ)
    (F : Type*) [Field F] [Algebra ℚ F] (b : PontosBar E F)
    (hb : ∀ σ : absoluteGaloisGroup F, acao E σ b = b) :
    b ∈ Set.range (Affine.Point.baseChange (W' := E) F (AlgebraicClosure F)) := by
  letI : IsGalois F (AlgebraicClosure F) := by
    letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
    infer_instance
  cases b with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    have hσ : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ x=x ∧ σ y=y := by
      intro σ
      have he := hb σ
      unfold acao at he
      rw [Affine.Point.map_some,Affine.Point.some.injEq] at he
      exact he
    have hx : x ∈ (⊥ : IntermediateField F (AlgebraicClosure F)) :=
      (InfiniteGalois.mem_bot_iff_fixed x).mpr fun σ => (hσ σ).1
    have hy : y ∈ (⊥ : IntermediateField F (AlgebraicClosure F)) :=
      (InfiniteGalois.mem_bot_iff_fixed y).mpr fun σ => (hσ σ).2
    obtain ⟨x₀,rfl⟩ := IntermediateField.mem_bot.mp hx
    obtain ⟨y₀,rfl⟩ := IntermediateField.mem_bot.mp hy
    have h₀ : (Affine.baseChange E F).Nonsingular x₀ y₀ :=
      (E.toAffine.baseChange_nonsingular
        (f := (Algebra.ofId F (AlgebraicClosure F)).restrictScalars ℚ)
        (Algebra.ofId F (AlgebraicClosure F)).injective x₀ y₀).mp h
    exact ⟨.some x₀ y₀ h₀,rfl⟩

/-- The actual local Selmer condition lifts to the coboundary of a division
point of a genuine F-rational point, for each prescribed local embedding. -/
theorem selmer_local_kummer_point (E : WeierstrassCurve ℚ) (n : ℕ)
    (z : selmerZ E n) (F : Type*) [Field F] [Algebra ℚ F]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F)
    (hloc : trivialEm E F z.val) :
    ∃ P : (Affine.baseChange E F).Point, ∃ m : PontosBar E F,
      n • m = Affine.Point.baseChange (W' := E) F (AlgebraicClosure F) P ∧
      ∀ σ : absoluteGaloisGroup F,
        Affine.Point.map ι ((z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) (res ι σ)) =
          acao E σ m-m := by
  obtain ⟨m,hm⟩ := hloc ι
  have hfix : ∀ σ : absoluteGaloisGroup F, acao E σ (n • m) = n • m := by
    intro σ
    have hz : n • z.val=0 := z.property.2
    have hzt := congrArg (fun f : cociclos E => (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) (res ι σ)) hz
    change n • (z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) (res ι σ)=0 at hzt
    have he : n • (acao E σ m-m)=0 := by
      rw [←hm σ,←map_nsmul,hzt,map_zero]
    rw [nsmul_sub,←map_nsmul] at he
    exact sub_eq_zero.mp he
  obtain ⟨P,hP⟩ := fixed_geometric_points_are_local E F (n • m) hfix
  exact ⟨P,m,hP.symm,hm⟩

/-- The statement specializes to every native completion in the original
local-triviality predicate; no informal local model is substituted. -/
theorem selmer_adic_kummer_point (E : WeierstrassCurve ℚ) (n : ℕ)
    (z : selmerZ E n) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ)) :
    ∃ P : (Affine.baseChange E (v.adicCompletion ℚ)).Point,
      ∃ m : PontosBar E (v.adicCompletion ℚ),
      n • m = Affine.Point.baseChange (W' := E) (v.adicCompletion ℚ)
        (AlgebraicClosure (v.adicCompletion ℚ)) P ∧
      ∀ σ : absoluteGaloisGroup (v.adicCompletion ℚ),
        Affine.Point.map ι ((z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) (res ι σ)) =
          acao E σ m-m := by
  exact selmer_local_kummer_point E n z _ ι (z.property.1.2 v)

#print axioms fixed_geometric_points_are_local
#print axioms selmer_local_kummer_point
#print axioms selmer_adic_kummer_point
end ATK.BSDEllipticLocalKummer

