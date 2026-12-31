import ATK.HodgeCyclicProjective20261231
import Mathlib.Algebra.MvPolynomial.Polynomial

open MvPolynomial Topology AlgebraicGeometry CategoryTheory
open ATK.HodgeAnalitico ATK.HodgeCyclicProjective20261231 ATK.HodgeOficial ATK.HodgeProjectiveRay20261230
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ATK.HodgeCyclicBranchExistence20261231
noncomputable section
set_option linter.all false
variable {I : Type} [Fintype I]

theorem eval_smul_homogeneous {F : MvPolynomial I ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (c : ℂ) (v : I → ℂ) :
    eval (c • v) F = c ^ d * eval v F := by
  rw [eval_eq,eval_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have := hF (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply,Finsupp.sum] using this
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [hdeg]
  ring

/-- A positive-degree homogeneous complex polynomial in at least two
coordinates always has a nonzero zero. The affine line through two
coordinate basis vectors is used only if neither is a root. Its restriction
cannot be constant because homogeneity would force the second endpoint
to vanish by continuity at zero. -/
theorem homogeneous_nonzero_branchPoint (F : MvPolynomial I ℂ) (d : ℕ)
    (hd : 0 < d) (hF : F.IsHomogeneous d) (a b : I) (hab : a ≠ b) :
    ∃ v : I → ℂ, v ≠ 0 ∧ eval v F = 0 := by
  classical
  let A : I → ℂ := Pi.single a 1
  let B : I → ℂ := Pi.single b 1
  have hA : A ≠ 0 := by intro h; have hh := congrFun h a; simp [A] at hh
  have hB : B ≠ 0 := by intro h; have hh := congrFun h b; simp [B] at hh
  by_cases ha : eval A F = 0
  · exact ⟨A,hA,ha⟩
  by_cases hb : eval B F = 0
  · exact ⟨B,hB,hb⟩
  let p : Polynomial ℂ := eval₂ Polynomial.C (fun i =>
    Polynomial.C (A i) + Polynomial.C (B i) * Polynomial.X) F
  have hpEval (t : ℂ) : p.eval t = eval (A+t • B) F := by
    unfold p
    rw [polynomial_eval_eval₂]
    have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
      ext x
      simp
    rw [he]
    change eval₂ (RingHom.id ℂ) _ F = eval₂ (RingHom.id ℂ) _ F
    congr 1
    funext i
    simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hdeg : p.degree ≠ 0 := by
    intro h
    have hpc := Polynomial.eq_C_of_degree_eq_zero h
    have hconst (t : ℂ) : eval (A+t • B) F = p.coeff 0 := by
      rw [← hpEval t,hpc]
      simp
    have hf : Continuous (fun t : ℂ => eval (t • A+B) F) :=
      (MvPolynomial.continuous_eval F).comp
        ((continuous_id.smul continuous_const).add continuous_const)
    have hg : Continuous (fun t : ℂ => t^d * p.coeff 0) :=
      (continuous_id.pow d).mul continuous_const
    have heq : Set.EqOn (fun t : ℂ => eval (t • A+B) F)
        (fun t : ℂ => t^d * p.coeff 0) ({0}ᶜ : Set ℂ) := by
      intro t ht
      have htn : t ≠ 0 := by simpa using ht
      have hv : t • (A+t⁻¹ • B) = t • A+B := by
        rw [smul_add,smul_smul,mul_inv_cancel₀ htn,one_smul]
      change eval (t • A+B) F = _
      rw [← hv,eval_smul_homogeneous hF,hconst]
    have he := congrFun (Continuous.ext_on (dense_compl_singleton (0:ℂ)) hf hg heq) 0
    exact hb (by simpa [Nat.ne_of_gt hd] using he)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨A+t • B,?_,?_⟩
  · intro he
    have hh := congrFun he a
    simp [A,B,Pi.single_eq_of_ne hab] at hh
  · rw [← hpEval]
    exact ht

theorem connected_cyclicProjective_twoCoordinates {N : ℕ} [Nonempty I]
    (e : Fin (N+1) ≃ Option I) (d : ℕ) (F : MvPolynomial I ℂ)
    (hd : 0 < d) (hF : F.IsHomogeneous d) (a b : I) (hab : a ≠ b) :
    ConnectedSpace (Zeros (cyclicIdeal e d F)) := by
  obtain ⟨z,hz,hroot⟩ := homogeneous_nonzero_branchPoint F d hd hF a b hab
  exact connected_cyclicProjective e d F hd hF z hz hroot

/-- For an actual projective closed immersion with cyclic equation of
positive degree and two other coordinates, no independent existence of a
nonzero branch point remains. -/
theorem embedded_cyclic_connected_twoCoordinates {N : ℕ} [Nonempty I]
    (e : Fin (N+1) ≃ Option I) (d : ℕ) (F : MvPolynomial I ℂ)
    (hd : 0 < d) (hF : F.IsHomogeneous d) (a b : I) (hab : a ≠ b)
    (W : VariedadeProjetivaLisa) (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i]
    (h : Set.range i = ProjectiveSpectrum.zeroLocus
      (homogeneousSubmodule (Fin (N+1)) ℂ) (cyclicIdeal e d F)) :
    ConnectedSpace (Zeros (embeddingIdeal W N i).toIdeal) := by
  obtain ⟨z,hz,hroot⟩ := homogeneous_nonzero_branchPoint F d hd hF a b hab
  exact embedded_cyclic_connected e d F hd hF z hz hroot W i h

#print axioms eval_smul_homogeneous
#print axioms homogeneous_nonzero_branchPoint
#print axioms connected_cyclicProjective_twoCoordinates
#print axioms embedded_cyclic_connected_twoCoordinates
end
end ATK.HodgeCyclicBranchExistence20261231
