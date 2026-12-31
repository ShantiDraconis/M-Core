import ATK.HodgeLinearProjective20261230

open MvPolynomial Topology
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeOfficialCycleLinear
open ATK.HodgeComponentsZero20261230 ATK.HodgeDegreeZeroClassMap20261230
open ATK.HodgeComponentsZeroResidual20261230 ATK.HodgeLinearProjective20261230
namespace ATK.HodgeSegreProjective20261231
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {N : ℕ} {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable (e : Fin (N+1) ≃ I × J)

def minor (i k : I) (j l : J) : MvPolynomial (Fin (N+1)) ℂ :=
  X (e.symm (i,j)) * X (e.symm (k,l)) - X (e.symm (i,l)) * X (e.symm (k,j))

theorem minor_homogeneous (i k : I) (j l : J) :
    (minor e i k j l).IsHomogeneous 2 := by
  unfold minor
  exact (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _) |>.sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

def segreIdeal : Ideal (MvPolynomial (Fin (N+1)) ℂ) :=
  Ideal.span {p | ∃ i k j l, p = minor e i k j l}

theorem segreIdeal_homogeneous :
    (segreIdeal e).IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ) := by
  unfold segreIdeal
  apply Ideal.homogeneous_span
  rintro p ⟨i,k,j,l,rfl⟩
  exact ⟨2,minor_homogeneous e i k j l⟩

def RankOne (v : V N) : Prop :=
  ∀ i k j l, v (e.symm (i,j)) * v (e.symm (k,l)) =
    v (e.symm (i,l)) * v (e.symm (k,j))

theorem mk_mem_segreZeros_iff (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Zeros (segreIdeal e) ↔ RankOne e v := by
  rw [mem_zeros_mk]
  constructor
  · intro h i k j l
    have q := h _ (Ideal.subset_span ⟨i,k,j,l,rfl⟩) 2 (minor_homogeneous e i k j l)
    simpa [minor,sub_eq_zero] using q
  · intro h
    have hk : segreIdeal e ≤ RingHom.ker (eval v) := by
      rw [segreIdeal, Ideal.span_le]
      rintro p ⟨i,k,j,l,rfl⟩
      change minor e i k j l ∈ RingHom.ker (eval v)
      rw [RingHom.mem_ker]
      simpa [minor,sub_eq_zero] using h i k j l
    intro f hf d hd
    exact RingHom.mem_ker.mp (hk hf)

def outer (a : I → ℂ) (b : J → ℂ) : V N :=
  fun t => a (e t).1 * b (e t).2

theorem outer_rankOne (a : I → ℂ) (b : J → ℂ) : RankOne e (outer e a b) := by
  intro i k j l
  simp [outer]
  ring

theorem outer_ne_zero {a : I → ℂ} {b : J → ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    outer e a b ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  intro h
  have he := congrFun h (e.symm (i,j))
  exact (mul_ne_zero hi hj) (by simpa [outer] using he)

theorem rankOne_factor (v : V N) (hv : v ≠ 0) (h : RankOne e v) :
    ∃ a : I → ℂ, ∃ b : J → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ outer e a b = v := by
  obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
    by_contra! hh
    exact hv (funext hh)
  let i := (e t).1
  let j := (e t).2
  have hp : v (e.symm (i,j)) ≠ 0 := by
    simpa [i,j] using ht
  let a : I → ℂ := fun k => v (e.symm (k,j))
  let b : J → ℂ := fun l => v (e.symm (i,l)) / v (e.symm (i,j))
  have ha : a ≠ 0 := by
    intro he
    exact hp (congrFun he i)
  have hb : b ≠ 0 := by
    intro he
    have hh := congrFun he j
    simp [b,hp] at hh
  refine ⟨a,b,ha,hb,?_⟩
  funext s
  change v (e.symm ((e s).1,j)) * (v (e.symm (i,(e s).2)) / v (e.symm (i,j))) = v s
  rw [← mul_div_assoc]
  apply (div_eq_iff hp).2
  simpa using (h (e s).1 i (e s).2 j).symm

/-- The rank-one condition is genuinely nonlinear when there are two rows
and two columns: the sum of two diagonal rank-one tensors violates a minor. -/
theorem rankOne_not_add_closed (i k : I) (j l : J) (hik : i ≠ k) (hjl : j ≠ l) :
    ∃ v w : V N, RankOne e v ∧ RankOne e w ∧ ¬ RankOne e (v+w) := by
  classical
  let a : I → ℂ := fun t => if t = i then 1 else 0
  let b : J → ℂ := fun t => if t = j then 1 else 0
  let c : I → ℂ := fun t => if t = k then 1 else 0
  let d : J → ℂ := fun t => if t = l then 1 else 0
  refine ⟨outer e a b,outer e c d,outer_rankOne e _ _,outer_rankOne e _ _,?_⟩
  intro h
  have he := h i k j l
  simp [outer,a,b,c,d,hik,hik.symm,hjl,hjl.symm] at he

theorem pathConnected_segreZeros : PathConnectedSpace (Zeros (segreIdeal e)) := by
  let _ : PathConnectedSpace {a : I → ℂ // a ≠ 0} := punctured_complex_pathConnected
  let _ : PathConnectedSpace {b : J → ℂ // b ≠ 0} := punctured_complex_pathConnected
  let g : {a : I → ℂ // a ≠ 0} × {b : J → ℂ // b ≠ 0} → Zeros (segreIdeal e) :=
    fun u => ⟨Projectivization.mk ℂ (outer e u.1.1 u.2.1)
      (outer_ne_zero e u.1.2 u.2.2),
      (mk_mem_segreZeros_iff e _ _).mpr (outer_rankOne e _ _)⟩
  have hG : Continuous g := by
    apply Continuous.subtype_mk
    apply (continuous_mk' N).comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro t
    exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd))
  have hs : Function.Surjective g := by
    intro p
    let v := p.1.rep
    have hv : v ≠ 0 := p.1.rep_nonzero
    have hp : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
    have h := (mk_mem_segreZeros_iff e v hv).mp (hp.symm ▸ p.2)
    obtain ⟨a,b,ha,hb,hab⟩ := rankOne_factor e v hv h
    refine ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext ?_⟩
    change Projectivization.mk ℂ (outer e a b) _ = p.1
    simp only [hab]
    exact hp
  exact hs.pathConnectedSpace hG

theorem segre_projective_componentCovered {C : ConstrucoesHodge}
    (W : VariedadeProjetivaLisa)
    (hX : C.an W = XC (segreIdeal e))
    (x : W.X) (hx : ringKrullDim (W.X.presheaf.stalk x) = 0)
    (hcl : C.cl W 0 (codimSingletonCycle W x 1) ≠ 0) :
    ComponentZeroCovered C W := by
  classical
  letI : PathConnectedSpace (C.an W) := by
    rw [hX]
    exact pathConnected_segreZeros e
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

theorem official_segre_projective_degree_zero {C : ConstrucoesHodge}
    (hC : Coerente C) (W : VariedadeProjetivaLisa)
    (hX : C.an W = XC (segreIdeal e))
    (x : W.X) (hx : ringKrullDim (W.X.presheaf.stalk x) = 0)
    (hcl : C.cl W 0 (codimSingletonCycle W x 1) ≠ 0) (a : H2p (C.an W) 0) :
    ∃ z ∈ CiclosCodim W.X 0, C.cl W 0 z = a := by
  classical
  obtain ⟨hfin,hpoint⟩ := segre_projective_componentCovered e W hX x hx hcl
  letI : Finite (ZerothHomotopy (C.an W)) := hfin
  letI : Fintype (ZerothHomotopy (C.an W)) := Fintype.ofFinite _
  exact degree_zero_from_component_points hC W hpoint a

#print axioms minor_homogeneous
#print axioms segreIdeal_homogeneous
#print axioms mk_mem_segreZeros_iff
#print axioms outer_rankOne
#print axioms outer_ne_zero
#print axioms rankOne_factor
#print axioms rankOne_not_add_closed
#print axioms pathConnected_segreZeros
#print axioms segre_projective_componentCovered
#print axioms official_segre_projective_degree_zero
end
end ATK.HodgeSegreProjective20261231
