import ATK.ParametricRelations
import ATK.ParametricSlotElimination

/-! Independent extraction before comparison. A value is admissible only
when one full assignment satisfies all constraints simultaneously. -/
namespace ATK.ParametricCore
open Set

def ValueSet {Types : ParameterId → Type u}
    (constraints : Assignment Types → Prop) (j : ParameterId) : Set (Types j) :=
  {v | ∃ x : Assignment Types, constraints x ∧ x j=v}

theorem value_membership {Types : ParameterId → Type u}
    (constraints : Assignment Types → Prop) (j : ParameterId) (v : Types j) :
    v ∈ ValueSet constraints j ↔ ∃ x : Assignment Types, constraints x ∧ x j=v := Iff.rfl

theorem valueSet_empty_iff {Types : ParameterId → Type u}
    (constraints : Assignment Types → Prop) (j : ParameterId) :
    ValueSet constraints j=∅ ↔ ¬∃ x : Assignment Types,constraints x := by
  constructor
  · intro h
    rintro ⟨x,hx⟩
    have hm : x j ∈ ValueSet constraints j := ⟨x,hx,rfl⟩
    rw [h] at hm
    exact hm
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro v ⟨x,hx,_⟩
    exact h ⟨x,hx⟩

theorem valueSet_unique_iff {Types : ParameterId → Type u}
    (constraints : Assignment Types → Prop) (j : ParameterId) (v : Types j) :
    ValueSet constraints j={v} ↔
      (∃ x : Assignment Types,constraints x) ∧
      ∀ x : Assignment Types,constraints x → x j=v := by
  constructor
  · intro h
    have hv : v∈ValueSet constraints j := by rw [h]; exact Set.mem_singleton v
    obtain ⟨x,hx,hv⟩ := hv
    refine ⟨⟨x,hx⟩,?_⟩
    intro y hy
    have hm : y j∈ValueSet constraints j := ⟨y,hy,rfl⟩
    rw [h] at hm
    exact hm
  · rintro ⟨⟨x,hx⟩,hall⟩
    ext w
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hall y hy
    · intro hw
      exact ⟨x,hx,(hall x hx).trans (Set.mem_singleton_iff.mp hw).symm⟩

theorem strengthen_valueSet {Types : ParameterId → Type u}
    (P Q : Assignment Types → Prop) (j : ParameterId)
    (h : ∀ x,Q x→P x) :
    ValueSet Q j ⊆ ValueSet P j := by
  rintro v ⟨x,hq,hx⟩
  exact ⟨x,h x hq,hx⟩

/-- Separate overlapping projections do not prove simultaneous
compatibility: the same full assignment is necessary. -/
theorem simultaneous_projection_subset {Types : ParameterId → Type u}
    (P Q : Assignment Types → Prop) (j : ParameterId) :
    ValueSet (fun x => P x∧Q x) j ⊆ ValueSet P j ∩ ValueSet Q j := by
  rintro v ⟨x,⟨hp,hq⟩,he⟩
  exact ⟨⟨x,hp,he⟩,⟨x,hq,he⟩⟩

/-- Concrete refutation of the converse, preserving the second coordinate. -/
theorem projection_intersection_can_overstate :
    ∃ P Q : Set (ℝ×ℝ), (Prod.fst '' (P∩Q)) ≠ (Prod.fst '' P)∩(Prod.fst '' Q) := by
  refine ⟨{(0,0)},{(0,1)},?_⟩
  intro h
  have hz : (0:ℝ)∈(Prod.fst '' ({(0,0)}:Set (ℝ×ℝ)))∩(Prod.fst '' ({(0,1)}:Set (ℝ×ℝ))) :=
    ⟨⟨(0,0),by simp,rfl⟩,⟨(0,1),by simp,rfl⟩⟩
  rw [←h] at hz
  obtain ⟨p,⟨hp,hq⟩,_⟩ := hz
  have he : ((0:ℝ),(0:ℝ))=((0:ℝ),(1:ℝ)) := (Set.mem_singleton_iff.mp hp).symm.trans (Set.mem_singleton_iff.mp hq)
  have hf := congrArg Prod.snd he
  norm_num at hf

/-- The post-extraction comparison is a genuine restriction, not an initial
value selection. Its intersection is computed on full assignments. -/
theorem compare_after_extraction {Types : ParameterId → Type u}
    (P : Assignment Types → Prop) (j : ParameterId) (reference : Types j) :
    reference∈ValueSet P j ↔ ∃ x : Assignment Types,P x ∧ x j=reference := Iff.rfl

#print axioms value_membership
#print axioms valueSet_empty_iff
#print axioms valueSet_unique_iff
#print axioms strengthen_valueSet
#print axioms simultaneous_projection_subset
#print axioms projection_intersection_can_overstate
#print axioms compare_after_extraction
end ATK.ParametricCore
