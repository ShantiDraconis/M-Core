import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Algebra.Algebra

open Classical IsDedekindDomain HeightOneSpectrum NumberField
open UniformSpace
open WithZeroTopology WithZeroMulInt
open scoped WithZero
namespace ATK.BSDCompletionLiesOver

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
variable [w.asIdeal.LiesOver v.asIdeal]

/-- Actual continuous ring map of the native completions induced by a
prime lying above a prime. No completion algebra is assumed. -/
noncomputable def completionMap : v.adicCompletion K →+* w.adicCompletion L :=
  (adicCompletion.equiv L w).symm.toRingHom.comp
    ((Completion.mapRingHom
      (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
      (uniformContinuous_algebraMap_liesOver K L v w).continuous).comp
      (adicCompletion.equiv K v).toRingHom)

theorem completionMap_continuous : Continuous (completionMap v w) := by
  unfold completionMap
  exact (adicCompletion.continuous_ofCompletion L w).comp
    (Completion.continuous_map.comp (adicCompletion.continuous_toCompletion K v))

/-- The extension really agrees with the algebraic field inclusion on
the dense original field. -/
theorem completionMap_on_field (x : K) :
    completionMap v w (algebraMap K (v.adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (algebraMap K L x) := by
  apply (adicCompletion.equiv L w).injective
  change _ = (algebraMap L (w.adicCompletion L) (algebraMap K L x)).toCompletion
  change (adicCompletion.equiv L w) ((adicCompletion.equiv L w).symm
    (Completion.mapRingHom (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L))) (uniformContinuous_algebraMap_liesOver K L v w).continuous
      ((adicCompletion.equiv K v) (algebraMap K (v.adicCompletion K) x)))) = _
  rw [RingEquiv.apply_symm_apply]
  change Completion.mapRingHom
      (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L))) (uniformContinuous_algebraMap_liesOver K L v w).continuous
      ((WithVal.toVal (v.valuation K) x : WithVal (v.valuation K)) : (v.valuation K).Completion) =
      ((WithVal.toVal (w.valuation L) (algebraMap K L x) : WithVal (w.valuation L)) : (w.valuation L).Completion)
  rw [Completion.mapRingHom_coe]
  simp [WithVal.algebraMap_left_apply,WithVal.algebraMap_right_apply]

noncomputable def completionAlgebra : Algebra (v.adicCompletion K) (w.adicCompletion L) :=
  (completionMap v w).toAlgebra

/-- The finite extension of completions is constructed from the native
prime-over relation and finite number fields, not introduced as a premise. -/
theorem completion_finite :
    letI := completionAlgebra v w
    Module.Finite (v.adicCompletion K) (w.adicCompletion L) := by
  letI := completionAlgebra v w
  letI : ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) :=
    continuousSMul_of_algebraMap _ _ (completionMap_continuous v w)
  letI : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K (w.adicCompletion L) x =
        completionMap v w (algebraMap K (v.adicCompletion K) x)
      rw [completionMap_on_field,IsScalarTower.algebraMap_apply K L (w.adicCompletion L)]
  infer_instance

section Extension
variable (τ : L ≃ₐ[K] L)
variable (hτ : ∀ x : L, w.valuation L (τ x) = w.valuation L x)
include hτ

private theorem withVal_aut_cont :
    Continuous (WithVal.congr (w.valuation L) (w.valuation L) τ.toRingEquiv) := by
  apply (uniformContinuous_of_continuousAt_zero
    (WithVal.congr (w.valuation L) (w.valuation L) τ.toRingEquiv).toRingHom ?_).continuous
  simp_rw [ContinuousAt,map_zero,(Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _),true_and,forall_const]
  intro γ
  refine ⟨γ,?_⟩
  intro x hx
  have he : (WithVal.valuation (w.valuation L)).restrict
      (WithVal.congr (w.valuation L) (w.valuation L) τ.toRingEquiv x) =
      (WithVal.valuation (w.valuation L)).restrict x := by
    apply (Valuation.restrict_inj _).mpr
    change w.valuation L (τ x.ofVal) = w.valuation L x.ofVal
    exact hτ _
  change (WithVal.valuation (w.valuation L)).restrict
      (WithVal.congr (w.valuation L) (w.valuation L) τ.toRingEquiv x) < γ.val
  rw [he]
  exact hx

private theorem withVal_aut_symm_cont :
    Continuous (WithVal.congr (w.valuation L) (w.valuation L) τ.toRingEquiv).symm := by
  rw [WithVal.congr_symm]
  apply withVal_aut_cont w τ.symm
  intro x
  simpa using (hτ (τ.symm x)).symm

/-- A valuation-preserving global automorphism extends to an actual ring
automorphism of the corresponding native completion. -/
noncomputable def completedAut :
    w.adicCompletion L ≃+* w.adicCompletion L :=
  ((adicCompletion.equiv L w).trans
    (Completion.mapRingEquiv (WithVal.congr (w.valuation L) (w.valuation L) τ.toRingEquiv)
      (withVal_aut_cont w τ hτ) (withVal_aut_symm_cont w τ hτ))).trans (adicCompletion.equiv L w).symm

theorem completedAut_continuous : Continuous (completedAut w τ hτ) := by
  unfold completedAut
  exact (adicCompletion.continuous_ofCompletion L w).comp
      (Completion.continuous_map.comp (adicCompletion.continuous_toCompletion L w))

theorem completedAut_on_field (x : L) :
    completedAut w τ hτ (algebraMap L (w.adicCompletion L) x) =
      algebraMap L (w.adicCompletion L) (τ x) := by
  apply (adicCompletion.equiv L w).injective
  change (adicCompletion.equiv L w) ((adicCompletion.equiv L w).symm
    ((Completion.mapRingEquiv (WithVal.congr (w.valuation L) (w.valuation L) τ.toRingEquiv)
      (withVal_aut_cont w τ hτ) (withVal_aut_symm_cont w τ hτ))
      ((adicCompletion.equiv L w) (algebraMap L (w.adicCompletion L) x)))) = _
  rw [RingEquiv.apply_symm_apply]
  change Completion.mapRingHom
    (WithVal.congr (w.valuation L) (w.valuation L) τ.toRingEquiv).toRingHom
    (withVal_aut_cont w τ hτ)
    ((WithVal.toVal (w.valuation L) x : WithVal (w.valuation L)) : (w.valuation L).Completion) =
    ((WithVal.toVal (w.valuation L) (τ x) : WithVal (w.valuation L)) : (w.valuation L).Completion)
  exact Completion.mapRingHom_coe (f := (WithVal.congr (w.valuation L) (w.valuation L) τ.toRingEquiv).toRingHom)
    (withVal_aut_cont w τ hτ) (WithVal.toVal (w.valuation L) x)

/-- The extended automorphism fixes the embedded base completion on the
whole field, by density, not merely on the original algebraic numbers. -/
theorem completedAut_fixes_base (x : v.adicCompletion K) :
    completedAut w τ hτ (completionMap v w x) = completionMap v w x := by
  have H := (v.denseRange_algebraMap (K:=K)).equalizer
    ((completedAut_continuous w τ hτ).comp (completionMap_continuous v w))
    (completionMap_continuous v w) (by
      funext a
      simp only [Function.comp_apply,completionMap_on_field,completedAut_on_field,AlgEquiv.commutes])
  exact congrFun H x

noncomputable def completedAlgAut :
    letI := completionAlgebra v w
    w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L := by
  letI := completionAlgebra v w
  exact { completedAut w τ hτ with
    commutes' := completedAut_fixes_base v w τ hτ }

theorem completedAut_valuation (x : w.adicCompletion L) :
    (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰) (completedAut w τ hτ x) =
      (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰) x := by
  let V : Valuation (w.adicCompletion L) ℤᵐ⁰ := Valued.v
  have hc : Continuous V := Valued.continuous_valuation_of_surjective
    (valuedAdicCompletion_surjective L w)
  have hh := (w.denseRange_algebraMap (K:=L)).equalizer
    (hc.comp (completedAut_continuous w τ hτ)) hc (by
      funext a
      simp only [Function.comp_apply,completedAut_on_field]
      change Valued.v (algebraMap L (w.adicCompletion L) (τ a)) =
        Valued.v (algebraMap L (w.adicCompletion L) a)
      simp only [algebraMap_adicCompletion,Function.comp_apply,Algebra.algebraMap_self_apply,
        adicCompletion.valued_coe]
      exact hτ a)
  exact congrFun hh x

/-- Residue-triviality on the original valuation-integral elements extends
to every integral element of the native completion by exact density and
the ultrametric estimate. -/
theorem completedAut_residue_small
    (hr : ∀ a : L, w.valuation L a ≤ 1 → w.valuation L (τ a-a) < 1)
    (x : w.adicCompletion L)
    (hx : (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰) x ≤ 1) :
    (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰) (completedAut w τ hτ x-x) < 1 := by
  let V : Valuation (w.adicCompletion L) ℤᵐ⁰ := Valued.v
  let U : Set (w.adicCompletion L) := {y | V (y-x) < 1}
  have hopen : IsOpen U := by
    change IsOpen {y : w.adicCompletion L | V (y-x) < 1}
    have h := (Valued.isOpen_ball (w.adicCompletion L) (Γ₀:=ℤᵐ⁰) 1).preimage
      (continuous_sub_right x)
    simpa only [Set.preimage_setOf_eq,Valuation.restrict_lt_one_iff] using h
  have hnon : U.Nonempty := ⟨x,by change V (x-x) < 1; simp⟩
  obtain ⟨a,ha⟩ := (w.denseRange_algebraMap (K:=L)).exists_mem_open hopen hnon
  let b := algebraMap L (w.adicCompletion L) a
  have hab : V (b-x) < 1 := ha
  have hb : V b ≤ 1 := by
    have h := V.map_add_le hab.le hx
    simpa only [sub_add_cancel] using h
  have hcoe (a : L) : V (algebraMap L (w.adicCompletion L) a)=w.valuation L a := by
    change Valued.v (algebraMap L (w.adicCompletion L) a)=_
    rw [algebraMap_adicCompletion,Function.comp_apply,Algebra.algebraMap_self_apply,
      adicCompletion.valued_coe]
  have haint : w.valuation L a ≤ 1 := by rwa [←hcoe]
  have hsig : V (completedAut w τ hτ b-b) < 1 := by
    change V (completedAut w τ hτ (algebraMap L (w.adicCompletion L) a)-
      algebraMap L (w.adicCompletion L) a) < 1
    rw [completedAut_on_field,←map_sub,hcoe]
    exact hr a haint
  have h1 : V (completedAut w τ hτ x-completedAut w τ hτ b) < 1 := by
    rw [←map_sub,completedAut_valuation]
    rw [←neg_sub,V.map_neg]
    exact hab
  have h2 : V (b-x) < 1 := hab
  have h3 := V.map_add_lt (V.map_add_lt h1 hsig) h2
  change V (completedAut w τ hτ x-x) < 1
  have he : completedAut w τ hτ x-completedAut w τ hτ b + (completedAut w τ hτ b-b)+(b-x) =
      completedAut w τ hτ x-x := by abel
  rwa [he] at h3

#print axioms completedAut_valuation
#print axioms completedAut_residue_small
end Extension

#print axioms withVal_aut_cont
#print axioms withVal_aut_symm_cont
#print axioms completedAut_continuous
#print axioms completedAut_on_field
#print axioms completedAut_fixes_base
#print axioms completedAlgAut
#print axioms completionMap_continuous
#print axioms completionMap_on_field
#print axioms completion_finite
end ATK.BSDCompletionLiesOver
