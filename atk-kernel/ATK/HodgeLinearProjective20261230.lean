import ATK.HodgeAnalitico
import ATK.HodgeDegreeZeroClassMap20261230
import ATK.HodgeComponentsZeroResidual20261230
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open MvPolynomial Topology
open ATK.HodgeAnalitico
open scoped BigOperators
open ATK.HodgeOficial ATK.HodgeOfficialCycleLinear ATK.HodgeComponentsZero20261230
open ATK.HodgeDegreeZeroClassMap20261230 ATK.HodgeComponentsZeroResidual20261230
namespace ATK.HodgeLinearProjective20261230

noncomputable def homogeneousLinearPolynomial {N : ℕ} (a : V N) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ i, C (a i) * X i

theorem homogeneousLinearPolynomial_degree {N : ℕ} (a : V N) :
    (homogeneousLinearPolynomial a).IsHomogeneous 1 := by
  unfold homogeneousLinearPolynomial
  exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X _ _)

theorem homogeneousLinearPolynomial_eval {N : ℕ} (a v : V N) :
    eval v (homogeneousLinearPolynomial a) = ∑ i, a i * v i := by
  simp [homogeneousLinearPolynomial]

noncomputable def linearIdeal {N : ℕ} (rows : Set (V N)) :
    Ideal (MvPolynomial (Fin (N + 1)) ℂ) :=
  Ideal.span (homogeneousLinearPolynomial '' rows)

def linearKernel {N : ℕ} (rows : Set (V N)) : Submodule ℂ (V N) where
  carrier := {v | ∀ a ∈ rows, ∑ i, a i * v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv a ha
    change (∑ i, a i * (u i + v i)) = 0
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, hu a ha, hv a ha, add_zero]
  smul_mem' := by
    intro c v hv a ha
    change (∑ i, a i * (c * v i)) = 0
    simp_rw [mul_left_comm (a _) c]
    rw [← Finset.mul_sum, hv a ha, mul_zero]

theorem mk_mem_linearZeros_iff {N : ℕ} (rows : Set (V N)) (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Zeros (linearIdeal rows) ↔ v ∈ linearKernel rows := by
  rw [mem_zeros_mk]
  constructor
  · intro h a ha
    rw [← homogeneousLinearPolynomial_eval]
    exact h _ (Ideal.subset_span ⟨a,ha,rfl⟩) 1 (homogeneousLinearPolynomial_degree a)
  · intro h
    have hk : linearIdeal rows ≤ RingHom.ker (eval v) := by
      rw [linearIdeal, Ideal.span_le]
      rintro f ⟨a,ha,rfl⟩
      change homogeneousLinearPolynomial a ∈ RingHom.ker (eval v)
      rw [RingHom.mem_ker, homogeneousLinearPolynomial_eval]
      exact h a ha
    intro f hf d hd
    exact RingHom.mem_ker.mp (hk hf)

theorem punctured_complex_pathConnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] :
    PathConnectedSpace {v : E // v ≠ 0} := by
  have hpos : 0 < Module.finrank ℂ E := Module.finrank_pos
  have hr : 1 < Module.finrank ℝ E := by
    rw [finrank_real_of_complex]
    omega
  have hh := isPathConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank hr) (0 : E)
  rw [isPathConnected_iff_pathConnectedSpace] at hh
  exact hh

theorem pathConnectedSpace_PN (N : ℕ) : PathConnectedSpace (PN N) := by
  let _ : PathConnectedSpace {v : V N // v ≠ 0} := punctured_complex_pathConnected
  have hsurj : Function.Surjective (Projectivization.mk' ℂ : {v : V N // v ≠ 0} → PN N) := by
    intro p
    induction p using Projectivization.ind with
    | h v hv => exact ⟨⟨v,hv⟩,rfl⟩
  exact hsurj.pathConnectedSpace (continuous_mk' N)

theorem pathConnectedSpace_linearZeros {N : ℕ} (rows : Set (V N))
    [Nontrivial (linearKernel rows)] :
    PathConnectedSpace (Zeros (linearIdeal rows)) := by
  classical
  let K := linearKernel rows
  let _ : PathConnectedSpace {v : K // v ≠ 0} := punctured_complex_pathConnected
  let g : {v : K // v ≠ 0} → Zeros (linearIdeal rows) := fun v =>
    ⟨Projectivization.mk ℂ (v.1 : V N) (fun h => v.2 (Subtype.ext h)),
      (mk_mem_linearZeros_iff rows _ _).mpr v.1.2⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply (continuous_mk' N).comp
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective g := by
    intro p
    let v := p.1.rep
    have hv : v ≠ 0 := p.1.rep_nonzero
    have hp : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
    have hk : v ∈ linearKernel rows := (mk_mem_linearZeros_iff rows v hv).mp (hp.symm ▸ p.2)
    refine ⟨⟨⟨v,hk⟩,fun h => hv (congrArg Subtype.val h)⟩,Subtype.ext ?_⟩
    exact hp
  exact hsurj.pathConnectedSpace hg

/-- The genuine linear projective zero locus produces the finite component witness
required by the existing B5 residual. One nonzero generic class suffices; no
component assignment or diagonal normalization is imposed. -/
theorem linear_projective_componentCovered {C : ConstrucoesHodge}
    (W : VariedadeProjetivaLisa) {N : ℕ} (rows : Set (V N))
    [Nontrivial (linearKernel rows)]
    (hX : C.an W = XC (linearIdeal rows))
    (x : W.X) (hx : ringKrullDim (W.X.presheaf.stalk x) = 0)
    (hcl : C.cl W 0 (codimSingletonCycle W x 1) ≠ 0) :
    ComponentZeroCovered C W := by
  classical
  letI : PathConnectedSpace (C.an W) := by
    rw [hX]
    exact pathConnectedSpace_linearZeros rows
  refine ⟨inferInstance,?_⟩
  intro i
  refine ⟨x,hx,?_,?_⟩
  · intro hq
    apply hcl
    apply componentCoordinates_injective (C.an W)
    intro j
    rw [Subsingleton.elim j i, hq, map_zero]
  · intro j hj
    exact (hj (Subsingleton.elim j i)).elim

/-- Exact replay of the codimension-zero original consumer for this geometric sector. -/
theorem official_linear_projective_degree_zero {C : ConstrucoesHodge}
    (hC : Coerente C) (W : VariedadeProjetivaLisa) {N : ℕ} (rows : Set (V N))
    [Nontrivial (linearKernel rows)]
    (hX : C.an W = XC (linearIdeal rows))
    (x : W.X) (hx : ringKrullDim (W.X.presheaf.stalk x) = 0)
    (hcl : C.cl W 0 (codimSingletonCycle W x 1) ≠ 0) (a : H2p (C.an W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, C.cl W 0 z = a := by
  classical
  obtain ⟨hfin,hpoint⟩ := linear_projective_componentCovered W rows hX x hx hcl
  letI : Finite (ZerothHomotopy (C.an W)) := hfin
  letI : Fintype (ZerothHomotopy (C.an W)) := Fintype.ofFinite _
  exact degree_zero_from_component_points hC W hpoint a

#print axioms linear_projective_componentCovered
#print axioms official_linear_projective_degree_zero
#print axioms homogeneousLinearPolynomial
#print axioms homogeneousLinearPolynomial_degree
#print axioms homogeneousLinearPolynomial_eval
#print axioms linearIdeal
#print axioms linearKernel
#print axioms mk_mem_linearZeros_iff
#print axioms punctured_complex_pathConnected
#print axioms pathConnectedSpace_PN
#print axioms pathConnectedSpace_linearZeros

end ATK.HodgeLinearProjective20261230