import ATK.BSDContinuationBound
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Rank-one Galois descent for the original B6 consumer.
This module does not assert existence of a quadratic Heegner field or the rank-one
Euler-system bound. It isolates the linear descent after those independent arithmetic
inputs. Rationalization is the actual Q tensor_Z point group, not a chosen rank proxy.
-/
open scoped TensorProduct
open WeierstrassCurve WeierstrassCurve.Affine
namespace ATK.BSDGZKTrace

abbrev RatPoints (A : Type*) [AddCommGroup A] := ℚ ⊗[ℤ] A

noncomputable def ratMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : RatPoints A →ₗ[ℚ] RatPoints B :=
  f.toIntLinearMap.baseChange ℚ

@[simp] theorem ratMap_tmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (q : ℚ) (a : A) :
    ratMap f (q ⊗ₜ[ℤ] a) = q ⊗ₜ[ℤ] f a := by
  simp [ratMap, LinearMap.baseChange_tmul]

section Trace
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A fixed-point image and involutive action construct the trace on the actual group. -/
theorem exists_trace (i : A →+ B) (s : B →+ B) (hi : Function.Injective i)
    (hii : ∀ a, s (i a) = i a) (hs : ∀ b, s (s b) = b)
    (hfix : ∀ b, s b = b → ∃ a, i a = b) :
    ∃ t : B →+ A, (∀ a, t (i a) = a + a) ∧ (∀ b, i (t b) = b + s b) := by
  classical
  have htr (b : B) : ∃ a, i a = b + s b := by
    apply hfix
    rw [map_add, hs]
    exact add_comm _ _
  let f : B → A := fun b => (htr b).choose
  have hf (b : B) : i (f b) = b + s b := (htr b).choose_spec
  let t : B →+ A :=
    { toFun := f
      map_zero' := by
        apply hi
        simp [hf]
      map_add' := by
        intro b c
        apply hi
        rw [hf, map_add i, hf, hf, map_add s]
        abel }
  refine ⟨t, ?_, ?_⟩
  · intro a
    apply hi
    change i (f (i a)) = i (a + a)
    simp [hf, hii]
  · exact hf

theorem rational_trace_left (i : A →+ B) (t : B →+ A)
    (ht : ∀ a, t (i a) = a + a) (u : RatPoints A) :
    ratMap t (ratMap i u) = u + u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul q a => simp [ht, TensorProduct.tmul_add]
  | add u v hu hv =>
    simp only [map_add, hu, hv]
    abel

theorem rational_trace_right (i : A →+ B) (s : B →+ B) (t : B →+ A)
    (ht : ∀ b, i (t b) = b + s b) (v : RatPoints B) :
    ratMap i (ratMap t v) = v + ratMap s v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul q b => simp [ht, TensorProduct.tmul_add]
  | add u v hu hv =>
    simp only [map_add, hu, hv]
    abel

theorem rational_fixed (i : A →+ B) (s : B →+ B)
    (hi : ∀ a, s (i a) = i a) (u : RatPoints A) :
    ratMap s (ratMap i u) = ratMap i u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul q a => simp [hi]
  | add u v hu hv => simp only [map_add, hu, hv]

private theorem add_self_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    {x : V} (hx : x + x = 0) : x = 0 := by
  have h : (2 : ℚ) • x = 0 := by simpa only [two_smul] using hx
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem rational_injective (i : A →+ B) (t : B →+ A)
    (ht : ∀ a, t (i a) = a + a) : Function.Injective (ratMap i) := by
  intro u v h
  have hzero : ratMap i (u - v) = 0 := by rw [map_sub, h, sub_self]
  have h2 := rational_trace_left i t ht (u - v)
  rw [hzero, map_zero] at h2
  exact sub_eq_zero.mp (add_self_zero h2.symm)

/-- A nonzero anti-invariant vector on a rank-one extension forces rank zero downstairs. -/
theorem rank_zero_of_minus (i : A →+ B) (s : B →+ B) (t : B →+ A)
    (hii : ∀ a, s (i a) = i a) (ht : ∀ a, t (i a) = a + a)
    (hr : Module.finrank ℚ (RatPoints B) = 1)
    (P : RatPoints B) (hP : P ≠ 0) (hm : ratMap s P = -P) :
    Module.finrank ℚ (RatPoints A) = 0 := by
  have hsall (v : RatPoints B) : ratMap s v = -v := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hr hP v
    rw [← hc, map_smul, hm, smul_neg]
  have hinj := rational_injective i t ht
  letI : FiniteDimensional ℚ (RatPoints B) := FiniteDimensional.of_finrank_eq_succ hr
  letI : FiniteDimensional ℚ (RatPoints A) := FiniteDimensional.of_injective _ hinj
  apply finrank_zero_iff_forall_zero.mpr
  intro u
  apply hinj
  rw [map_zero]
  apply add_self_zero
  calc
    ratMap i u + ratMap i u = ratMap s (ratMap i u) + ratMap i u :=
      congrArg (fun z => z + ratMap i u) (rational_fixed i s hii u).symm
    _ = 0 := by rw [hsall]; simp

/-- A nonzero invariant vector on a rank-one extension forces rank one downstairs. -/
theorem rank_one_of_plus (i : A →+ B) (s : B →+ B) (t : B →+ A)
    (htA : ∀ a, t (i a) = a + a) (htB : ∀ b, i (t b) = b + s b)
    (hr : Module.finrank ℚ (RatPoints B) = 1)
    (P : RatPoints B) (hP : P ≠ 0) (hp : ratMap s P = P) :
    Module.finrank ℚ (RatPoints A) = 1 := by
  have hsall (v : RatPoints B) : ratMap s v = v := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hr hP v
    rw [← hc, map_smul, hp]
  have hsurj : Function.Surjective (ratMap i) := by
    intro v
    refine ⟨(1 / 2 : ℚ) • ratMap t v, ?_⟩
    rw [map_smul, rational_trace_right i s t htB, hsall,
      ← two_smul ℚ v, smul_smul]
    norm_num
  exact (LinearEquiv.ofBijective (ratMap i)
    ⟨rational_injective i t htA, hsurj⟩).finrank_eq.trans hr

end Trace

/-- Canonical rationalization has the original Mordell-Weil rank. The only
finiteness input is the already recovered Mordell-Weil theorem. -/
theorem rationalized_rank (E : ATK.LigacaoBSD.CurvaQ) :
    Module.finrank ℚ (RatPoints E.1.toAffine.Point) =
      (ATK.LigacaoBSD.postoMW E.1).toNat := by
  have hfin := ATK.MordellWeilGeral.mordellWeil E.1 E.2
  have hc : Module.rank ℤ E.1.toAffine.Point =
      ↑((ATK.LigacaoBSD.postoMW E.1).toNat) :=
    Cardinal.toENat_eq_natCast.mp
      (ENat.natCast_toNat hfin).symm
  calc
    Module.finrank ℚ (RatPoints E.1.toAffine.Point) =
        Module.finrank ℤ E.1.toAffine.Point :=
      (TensorProduct.isBaseChange ℤ E.1.toAffine.Point ℚ).finrank_eq
    _ = _ := Module.finrank_eq_of_rank_eq hc

/-- Exact pointwise consumer of the original B6. The auxiliary group can be
specialized to E(K); the next theorem makes that specialization explicit. -/
theorem rank_of_trace_line (E : ATK.LigacaoBSD.CurvaQ)
    {B : Type*} [AddCommGroup B]
    (i : E.1.toAffine.Point →+ B) (s : B →+ B) (t : B →+ E.1.toAffine.Point)
    (hii : ∀ a, s (i a) = i a)
    (htA : ∀ a, t (i a) = a + a) (htB : ∀ b, i (t b) = b + s b)
    (hr : Module.finrank ℚ (RatPoints B) = 1)
    (P : RatPoints B) (hP : P ≠ 0)
    (ha : ATK.BSDRefinada.modeloCompleto.analyticRank E ≤ 1)
    (hsgn : ratMap s P = if ATK.BSDRefinada.modeloCompleto.analyticRank E = 0
      then -P else P) :
    ATK.BSDRefinada.modeloCompleto.rank E = ATK.BSDRefinada.modeloCompleto.analyticRank E := by
  change (ATK.LigacaoBSD.postoMW E.1).toNat =
    ATK.BSDRefinada.modeloCompleto.analyticRank E
  rw [← rationalized_rank E]
  by_cases h0 : ATK.BSDRefinada.modeloCompleto.analyticRank E = 0
  · rw [h0]
    apply rank_zero_of_minus i s t hii htA hr P hP
    simpa only [h0, if_true] using hsgn
  · have h1 : ATK.BSDRefinada.modeloCompleto.analyticRank E = 1 := by omega
    rw [h1]
    apply rank_one_of_plus i s t htA htB hr P hP
    simpa only [h0, if_false] using hsgn

/-! A generalized exact fixed-point descent, adapted from
ATK.MordellWeilGeral.fixos_racionais (which used the cubic splitting field). -/
theorem fixed_points_rational (W : WeierstrassCurve ℚ) (K : Type*)
    [Field K] [Algebra ℚ K] [IsGalois ℚ K] [DecidableEq K]
    (b : (W.baseChange K).toAffine.Point)
    (hb : ∀ τ : K ≃ₐ[ℚ] K, Point.map (W' := W) (τ : K →ₐ[ℚ] K) b = b) :
    b ∈ Set.range (Point.baseChange (W' := W) ℚ K) := by
  cases b with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hτ : ∀ τ : K ≃ₐ[ℚ] K, τ x = x ∧ τ y = y := by
      intro τ
      have h := hb τ
      rw [Point.map_some, Point.some.injEq] at h
      exact h
    have hx : x ∈ (⊥ : IntermediateField ℚ K) :=
      (InfiniteGalois.mem_bot_iff_fixed x).mpr fun τ => (hτ τ).1
    have hy : y ∈ (⊥ : IntermediateField ℚ K) :=
      (InfiniteGalois.mem_bot_iff_fixed y).mpr fun τ => (hτ τ).2
    obtain ⟨x₀, rfl⟩ := IntermediateField.mem_bot.mp hx
    obtain ⟨y₀, rfl⟩ := IntermediateField.mem_bot.mp hy
    have h₀ : (WeierstrassCurve.Affine.baseChange W ℚ).Nonsingular x₀ y₀ :=
      ((WeierstrassCurve.Affine.baseChange W ℚ).baseChange_nonsingular
        (f := Algebra.ofId ℚ K) (Algebra.ofId ℚ K).injective x₀ y₀).mp h
    exact ⟨.some x₀ y₀ h₀, rfl⟩

/-- Enumerating the automorphisms by the identity and one candidate forces
the candidate to be an involution. No degree or involution hypothesis is needed. -/
theorem involution_of_two_automorphisms (K : Type*) [Field K] [Algebra ℚ K]
    (σ : K ≃ₐ[ℚ] K)
    (hg : ∀ τ : K ≃ₐ[ℚ] K, τ = (1 : K ≃ₐ[ℚ] K) ∨ τ = σ) :
    ∀ x : K, σ (σ x) = x := by
  intro x
  rcases hg (σ.trans σ) with he | he
  · exact congrArg (fun τ : K ≃ₐ[ℚ] K => τ x) he
  · have hx : σ (σ x) = σ x := congrArg (fun τ : K ≃ₐ[ℚ] K => τ x) he
    exact hx.trans (σ.injective hx)

/-- The Galois extension and conjugation are faithful point-group maps. The
arithmetic assumptions still needed are the rank-one bound and signed nonzero point,
along with choosing the appropriate auxiliary Galois extension/conjugation. -/
theorem b6_case_of_quadratic_line (E : ATK.LigacaoBSD.CurvaQ)
    (K : Type*) [Field K] [Algebra ℚ K] [IsGalois ℚ K] [DecidableEq K]
    (σ : K ≃ₐ[ℚ] K)
    (hg : ∀ τ : K ≃ₐ[ℚ] K, τ = (1 : K ≃ₐ[ℚ] K) ∨ τ = σ)
    (hr : Module.finrank ℚ (RatPoints (E.1.baseChange K).toAffine.Point) = 1)
    (P : RatPoints (E.1.baseChange K).toAffine.Point) (hP : P ≠ 0)
    (ha : ATK.BSDRefinada.modeloCompleto.analyticRank E ≤ 1)
    (hsgn : ratMap (Point.map (W' := E.1) (σ : K →ₐ[ℚ] K)) P =
      if ATK.BSDRefinada.modeloCompleto.analyticRank E = 0 then -P else P) :
    ATK.BSDRefinada.modeloCompleto.rank E = ATK.BSDRefinada.modeloCompleto.analyticRank E := by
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
  exact rank_of_trace_line E i s t hii htA htB hr P hP ha hsgn

/-- Identify the true analytic order of any supplied entire continuation with
the original model. This avoids any use of the rank+1 fallback branch. -/
theorem analyticRank_of_continuacao (E : ATK.LigacaoBSD.CurvaQ)
    {F : ℂ → ℂ} (hF : ATK.LigacaoBSD.Continuacao E.1 F) :
    ATK.BSDRefinada.modeloCompleto.analyticRank E = (analyticOrderAt F 1).toNat := by
  classical
  change ATK.LigacaoBSD.postoAnalitico E = _
  unfold ATK.LigacaoBSD.postoAnalitico
  have hex : ∃ G : ℂ → ℂ, ATK.LigacaoBSD.Continuacao E.1 G := ⟨F, hF⟩
  rw [dif_pos hex, ATK.LigacaoBSD.ordem_bem_definida (Classical.choose_spec hex) hF]

/-- There is no loss to the top-to-zero convention in this genuine continuation. -/
theorem analyticRank_cast_of_continuacao (E : ATK.LigacaoBSD.CurvaQ)
    {F : ℂ → ℂ} (hF : ATK.LigacaoBSD.Continuacao E.1 F) :
    (ATK.BSDRefinada.modeloCompleto.analyticRank E : ℕ∞) = analyticOrderAt F 1 := by
  rw [analyticRank_of_continuacao E hF]
  exact ENat.natCast_toNat (ATK.BSDContinuationBound.finite_order_of_continuation hF)

/-- The same exact B6 consumer from analytic data of the actual continuation.
The arithmetic producer must establish the real rank-one bound and signed
nonzero point of E(K), not a rank equality of E(Q). -/
theorem b6_case_of_continued_quadratic_line (E : ATK.LigacaoBSD.CurvaQ)
    {F : ℂ → ℂ} (hF : ATK.LigacaoBSD.Continuacao E.1 F)
    (K : Type*) [Field K] [Algebra ℚ K] [IsGalois ℚ K] [DecidableEq K]
    (σ : K ≃ₐ[ℚ] K)
    (hg : ∀ τ : K ≃ₐ[ℚ] K, τ = (1 : K ≃ₐ[ℚ] K) ∨ τ = σ)
    (hr : Module.finrank ℚ (RatPoints (E.1.baseChange K).toAffine.Point) = 1)
    (P : RatPoints (E.1.baseChange K).toAffine.Point) (hP : P ≠ 0)
    (ha : (analyticOrderAt F 1).toNat ≤ 1)
    (hsgn : ratMap (Point.map (W' := E.1) (σ : K →ₐ[ℚ] K)) P =
      if (analyticOrderAt F 1).toNat = 0 then -P else P) :
    ATK.BSDRefinada.modeloCompleto.rank E = ATK.BSDRefinada.modeloCompleto.analyticRank E := by
  have h := analyticRank_of_continuacao E hF
  exact b6_case_of_quadratic_line E K σ hg hr P hP
    (by simpa only [h] using ha) (by simpa only [h] using hsgn)

end ATK.BSDGZKTrace

#print axioms ATK.BSDGZKTrace.ratMap_tmul
#print axioms ATK.BSDGZKTrace.exists_trace
#print axioms ATK.BSDGZKTrace.rational_trace_left
#print axioms ATK.BSDGZKTrace.rational_trace_right
#print axioms ATK.BSDGZKTrace.rational_fixed
#print axioms ATK.BSDGZKTrace.rational_injective
#print axioms ATK.BSDGZKTrace.rank_zero_of_minus
#print axioms ATK.BSDGZKTrace.rank_one_of_plus
#print axioms ATK.BSDGZKTrace.rationalized_rank
#print axioms ATK.BSDGZKTrace.rank_of_trace_line
#print axioms ATK.BSDGZKTrace.fixed_points_rational
#print axioms ATK.BSDGZKTrace.b6_case_of_quadratic_line
#print axioms ATK.BSDGZKTrace.analyticRank_of_continuacao
#print axioms ATK.BSDGZKTrace.b6_case_of_continued_quadratic_line
#print axioms ATK.BSDGZKTrace.analyticRank_cast_of_continuacao

#print axioms ATK.BSDGZKTrace.involution_of_two_automorphisms
