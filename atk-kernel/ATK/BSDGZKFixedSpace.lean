import ATK.BSDGZKTrace
namespace ATK.BSDGZKFixedSpace
open ATK.BSDGZKTrace
open scoped TensorProduct
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

noncomputable def fixedSpace (s : B →+ B) : Submodule ℚ (RatPoints B) :=
  LinearMap.ker (ratMap s - LinearMap.id)

theorem mem_fixedSpace (s : B →+ B) (v : RatPoints B) :
    v ∈ fixedSpace s ↔ ratMap s v = v := by
  rw [fixedSpace, LinearMap.mem_ker]
  simp [LinearMap.sub_apply, sub_eq_zero]

noncomputable def rationalFixedEquiv
    (i : A →+ B) (s : B →+ B) (t : B →+ A)
    (hii : ∀ a, s (i a) = i a)
    (htA : ∀ a, t (i a) = a + a)
    (htB : ∀ b, i (t b) = b + s b) :
    RatPoints A ≃ₗ[ℚ] fixedSpace s := by
  let f := (ratMap i).codRestrict (fixedSpace s)
    (fun u => (mem_fixedSpace s _).mpr (rational_fixed i s hii u))
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro u v huv
    apply rational_injective i t htA
    exact congrArg Subtype.val huv
  · intro v
    refine ⟨(1 / 2 : ℚ) • ratMap t v.1, ?_⟩
    apply Subtype.ext
    change ratMap i ((1 / 2 : ℚ) • ratMap t v.1) = v.1
    rw [map_smul, rational_trace_right i s t htB, (mem_fixedSpace s _).mp v.2,
      ← two_smul ℚ v.1, smul_smul]
    norm_num

theorem fixedSpace_finrank
    (i : A →+ B) (s : B →+ B) (t : B →+ A)
    (hii : ∀ a, s (i a) = i a)
    (htA : ∀ a, t (i a) = a + a)
    (htB : ∀ b, i (t b) = b + s b) :
    Module.finrank ℚ (fixedSpace s) = Module.finrank ℚ (RatPoints A) :=
  (rationalFixedEquiv i s t hii htA htB).finrank_eq.symm

open WeierstrassCurve WeierstrassCurve.Affine

/-- Genuine rational points are exactly the invariant rationalized points
in a Galois extension with at most two automorphisms. No full extension rank
bound or assumption of BSD enters. -/
theorem quadratic_fixed_rank (E : ATK.LigacaoBSD.CurvaQ)
    (K : Type*) [Field K] [Algebra ℚ K] [IsGalois ℚ K] [DecidableEq K]
    (σ : K ≃ₐ[ℚ] K)
    (hg : ∀ τ : K ≃ₐ[ℚ] K, τ = (1 : K ≃ₐ[ℚ] K) ∨ τ = σ) :
    Module.finrank ℚ (fixedSpace
      (Point.map (W' := E.1) (σ : K →ₐ[ℚ] K))) =
      ATK.BSDRefinada.modeloCompleto.rank E := by
  let W := E.1
  let i := Point.baseChange (W' := W) ℚ K
  let s := Point.map (W' := W) (σ : K →ₐ[ℚ] K)
  have hi : Function.Injective i := Point.map_injective _
  have hii : ∀ a, s (i a) = i a := fun a =>
    Point.map_baseChange (W' := W) (F := ℚ) (K := K) (L := K) (σ : K →ₐ[ℚ] K) a
  have hs : ∀ b, s (s b) = b := by
    intro b
    have hc : (σ : K →ₐ[ℚ] K).comp (σ : K →ₐ[ℚ] K) = AlgHom.id ℚ K := by
      ext x
      exact involution_of_two_automorphisms K σ hg x
    change Point.map (W' := W) (σ : K →ₐ[ℚ] K)
      (Point.map (W' := W) (σ : K →ₐ[ℚ] K) b) = b
    rw [Point.map_map, hc]
    cases b <;> rfl
  have hfix : ∀ b, s b = b → ∃ a, i a = b := by
    intro b hb
    apply fixed_points_rational W K b
    intro τ
    rcases hg τ with rfl | rfl
    · cases b <;> rfl
    · exact hb
  obtain ⟨t, htA, htB⟩ := exists_trace i s hi hii hs hfix
  change Module.finrank ℚ (fixedSpace s) = (ATK.LigacaoBSD.postoMW E.1).toNat
  exact (fixedSpace_finrank i s t hii htA htB).trans (rationalized_rank E)

/-- For any analytic rank, it suffices to exhibit the exact invariant basis.
The sign decomposition does not constrain the anti-invariant directions. -/
theorem rank_of_invariant_basis (E : ATK.LigacaoBSD.CurvaQ)
    {F : ℂ → ℂ} (hF : ATK.LigacaoBSD.Continuacao E.1 F)
    (K : Type*) [Field K] [Algebra ℚ K] [IsGalois ℚ K] [DecidableEq K]
    (σ : K ≃ₐ[ℚ] K)
    (hg : ∀ τ : K ≃ₐ[ℚ] K, τ = (1 : K ≃ₐ[ℚ] K) ∨ τ = σ)
    (b : Module.Basis (Fin (analyticOrderAt F 1).toNat) ℚ
      (fixedSpace (Point.map (W' := E.1) (σ : K →ₐ[ℚ] K)))) :
    ATK.BSDRefinada.modeloCompleto.rank E =
      ATK.BSDRefinada.modeloCompleto.analyticRank E := by
  rw [← quadratic_fixed_rank E K σ hg, analyticRank_of_continuacao E hF]
  simpa using Module.finrank_eq_card_basis b

end ATK.BSDGZKFixedSpace
#print axioms ATK.BSDGZKFixedSpace.mem_fixedSpace
#print axioms ATK.BSDGZKFixedSpace.rationalFixedEquiv
#print axioms ATK.BSDGZKFixedSpace.fixedSpace_finrank
#print axioms ATK.BSDGZKFixedSpace.quadratic_fixed_rank
#print axioms ATK.BSDGZKFixedSpace.rank_of_invariant_basis
