import ATK.HodgeSegreProjective20261231
import ATK.HodgeRationalNormalCurve20261231

open MvPolynomial Topology AlgebraicGeometry CategoryTheory
open ATK.HodgeAnalitico ATK.HodgeOficial ATK.HodgeLinearProjective20261230
open ATK.HodgeProjectiveRay20261230
open ATK.HodgeSegreProjective20261231
open ATK.HodgeRationalNormalCurve20261231
attribute [local instance] MvPolynomial.gradedAlgebra
namespace ATK.HodgeSegreVeronese20261231
noncomputable section
set_option linter.all false

variable {N d : ℕ} {I : Type} [Fintype I] [Nonempty I]
variable (e : Fin (N+1) ≃ I × Fin (d+1))

/-- The genuine row relations defining the Segre-Veronese locus in its
actual projective coordinates. Degree remains two in the target space,
for every independent source Veronese degree d. -/
def rowBinomial (i : I) (j k l m : Fin (d+1)) : MvPolynomial (Fin (N+1)) ℂ :=
  X (e.symm (i,j))*X (e.symm (i,k)) - X (e.symm (i,l))*X (e.symm (i,m))

def rowRelationsIdeal : Ideal (MvPolynomial (Fin (N+1)) ℂ) :=
  Ideal.span {p | ∃ i : I, ∃ j k l m : Fin (d+1), j.val+k.val=l.val+m.val ∧ p = rowBinomial e i j k l m}

def segreVeroneseIdeal : Ideal (MvPolynomial (Fin (N+1)) ℂ) :=
  segreIdeal e ⊔ rowRelationsIdeal e

def RowRelations (v : V N) : Prop :=
  ∀ i : I, Relations d (fun j => v (e.symm (i,j)))

theorem rowBinomial_homogeneous (i : I) (j k l m : Fin (d+1)) :
    (rowBinomial e i j k l m).IsHomogeneous 2 :=
  ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

theorem rowRelationsIdeal_homogeneous :
    (rowRelationsIdeal e).IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ) := by
  unfold rowRelationsIdeal
  apply Ideal.homogeneous_span
  rintro p ⟨i,j,k,l,m,h,rfl⟩
  exact ⟨2,rowBinomial_homogeneous e i j k l m⟩

theorem segreVeroneseIdeal_homogeneous :
    (segreVeroneseIdeal e).IsHomogeneous (homogeneousSubmodule (Fin (N+1)) ℂ) := by
  unfold segreVeroneseIdeal
  exact (segreIdeal_homogeneous e).sup (rowRelationsIdeal_homogeneous e)

theorem mk_mem_segreVeronese_iff (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Zeros (segreVeroneseIdeal e) ↔
      RankOne e v ∧ RowRelations e v := by
  rw [mem_zeros_mk]
  constructor
  · intro h
    constructor
    · apply (mk_mem_segreZeros_iff e v hv).mp
      rw [mem_zeros_mk]
      intro f hf n hd
      exact h f ((le_sup_left : segreIdeal e ≤ segreVeroneseIdeal e) hf) n hd
    · intro i j k l m hsum
      have hf : rowBinomial e i j k l m ∈ rowRelationsIdeal e :=
        Ideal.subset_span ⟨i,j,k,l,m,hsum,rfl⟩
      have he := h _ ((le_sup_right : rowRelationsIdeal e ≤ segreVeroneseIdeal e) hf) 2
        (rowBinomial_homogeneous e i j k l m)
      simpa [rowBinomial,sub_eq_zero] using he
  · rintro ⟨hr,hrows⟩
    have hk₁ : segreIdeal e ≤ RingHom.ker (eval v) := by
      rw [segreIdeal,Ideal.span_le]
      rintro f ⟨i,k,j,l,rfl⟩
      change minor e i k j l ∈ RingHom.ker (eval v)
      rw [RingHom.mem_ker]
      simpa [minor,sub_eq_zero] using hr i k j l
    have hk₂ : rowRelationsIdeal e ≤ RingHom.ker (eval v) := by
      rw [rowRelationsIdeal,Ideal.span_le]
      rintro f ⟨i,j,k,l,m,h,rfl⟩
      change rowBinomial e i j k l m ∈ RingHom.ker (eval v)
      rw [RingHom.mem_ker]
      simpa [rowBinomial,sub_eq_zero] using hrows i j k l m h
    have hk : segreVeroneseIdeal e ≤ RingHom.ker (eval v) :=
      sup_le hk₁ hk₂
    intro f hf n hd
    exact RingHom.mem_ker.mp (hk hf)

theorem rowRelations_outer (a : I → ℂ) (x y : ℂ) :
    RowRelations e (outer e a (veronese d x y)) := by
  intro i j k l m hsum
  simp only [outer,Equiv.apply_symm_apply]
  calc
    _ = (a i * a i) * (veronese d x y j * veronese d x y k) := by ring
    _ = (a i * a i) * (veronese d x y l * veronese d x y m) := by
      rw [veronese_relations d x y j k l m hsum]
    _ = _ := by ring

/-- Exact reconstruction of every nonzero homogeneous representative,
including all vanishing-coordinate and infinity-endpoint cases, using
one actual nonzero row of the rank-one factor. -/
theorem segreVeronese_factor (hd : 0 < d) (v : V N) (hv : v ≠ 0)
    (hr : RankOne e v) (hrows : RowRelations e v) :
    ∃ a : I → ℂ, ∃ x y : ℂ, a ≠ 0 ∧ (x ≠ 0 ∨ y ≠ 0) ∧
      outer e a (veronese d x y) = v := by
  obtain ⟨a,b,ha,hb,hab⟩ := rankOne_factor e v hv hr
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hh
    exact ha (funext hh)
  have hRel : Relations d b := by
    intro j k l m hsum
    have h := hrows i j k l m hsum
    rw [← hab] at h
    simp only [outer,Equiv.apply_symm_apply] at h
    apply mul_left_cancel₀ (mul_ne_zero hi hi)
    calc
      _ = a i * b j * (a i * b k) := by ring
      _ = a i * b l * (a i * b m) := h
      _ = _ := by ring
  obtain ⟨x,y,hxy,hbxy⟩ := relations_factor d hd b hb hRel
  exact ⟨a,x,y,ha,hxy,by rw [hbxy,hab]⟩

theorem pathConnected_segreVeronese (hd : 0 < d) :
    PathConnectedSpace (Zeros (segreVeroneseIdeal e)) := by
  let _ : PathConnectedSpace {a : I → ℂ // a ≠ 0} := punctured_complex_pathConnected
  let _ : PathConnectedSpace {v : ℂ × ℂ // v ≠ 0} := punctured_complex_pathConnected
  let hn (v : {v : ℂ × ℂ // v ≠ 0}) : v.1.1 ≠ 0 ∨ v.1.2 ≠ 0 := by
    by_contra! h
    exact v.2 (Prod.ext h.1 h.2)
  let g : {a : I → ℂ // a ≠ 0} × {v : ℂ × ℂ // v ≠ 0} →
      Zeros (segreVeroneseIdeal e) :=
    fun q =>
      ⟨Projectivization.mk ℂ (outer e q.1.1 (veronese d q.2.1.1 q.2.1.2))
        (outer_ne_zero e q.1.2 (veronese_ne_zero d _ _ (hn q.2))),
       (mk_mem_segreVeronese_iff e _ _).mpr
         ⟨outer_rankOne e _ _,rowRelations_outer e _ _ _⟩⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply (continuous_mk' N).comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro t
    exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)).mul
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).pow _).mul
       ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).pow _))
  have hs : Function.Surjective g := by
    intro p
    let v := p.1.rep
    have hv : v ≠ 0 := p.1.rep_nonzero
    have he : Projectivization.mk ℂ v hv = p.1 := p.1.mk_rep
    have hr := (mk_mem_segreVeronese_iff e v hv).mp (he.symm ▸ p.2)
    obtain ⟨a,x,y,ha,hxy,h⟩ := segreVeronese_factor e hd v hv hr.1 hr.2
    have hxy' : (x,y) ≠ (0 : ℂ × ℂ) := by
      intro hh
      exact hxy.elim (fun hx => hx (congrArg Prod.fst hh)) (fun hy => hy (congrArg Prod.snd hh))
    refine ⟨(⟨a,ha⟩,⟨(x,y),hxy'⟩),Subtype.ext ?_⟩
    change Projectivization.mk ℂ (outer e a (veronese d x y)) _ = p.1
    simp only [h]
    exact he
  exact hs.pathConnectedSpace hg

theorem embedded_segreVeronese_pathConnected (hd : 0 < d) (W : VariedadeProjetivaLisa)
    (i : W.X ⟶ espacoProjetivo N) [IsClosedImmersion i]
    (h : Set.range i = ProjectiveSpectrum.zeroLocus
      (homogeneousSubmodule (Fin (N+1)) ℂ) (segreVeroneseIdeal e)) :
    PathConnectedSpace (Zeros (embeddingIdeal W N i).toIdeal) := by
  change Set.range (fun x : W.X => (show ProjectiveSpectrum
      (homogeneousSubmodule (Fin (N+1)) ℂ) from i x)) = _ at h
  have heq : Zeros (embeddingIdeal W N i).toIdeal = Zeros (segreVeroneseIdeal e) :=
    (embeddedRay_preimage W N i).symm.trans
      ((congrArg (Set.preimage (analyticToSpectrum (N := N))) h).trans
        (analyticToSpectrum_zeroLocus _ (segreVeroneseIdeal_homogeneous e)))
  rw [heq]
  exact pathConnected_segreVeronese e hd

#print axioms rowBinomial_homogeneous
#print axioms rowRelationsIdeal_homogeneous
#print axioms segreVeroneseIdeal_homogeneous
#print axioms mk_mem_segreVeronese_iff
#print axioms rowRelations_outer
#print axioms segreVeronese_factor
#print axioms pathConnected_segreVeronese
#print axioms embedded_segreVeronese_pathConnected
end
end ATK.HodgeSegreVeronese20261231
