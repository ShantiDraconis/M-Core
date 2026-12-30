import ATK.ParametricCatalog

/-! Exact heterogeneous elimination on the 186 native catalog slots.
A slot can only be removed from the free domain after an actual function
from all remaining slots to its original type is certified. -/
namespace ATK.ParametricCore
universe u

def Remaining (Types : ParameterId → Type u) (omitted : ParameterId) :=
  (i : {i : ParameterId // i ≠ omitted}) → Types i.val

def restrictSlot {Types : ParameterId → Type u} (q : ParameterId)
    (x : Assignment Types) : Remaining Types q := fun i => x i.val

noncomputable def fillSlot {Types : ParameterId → Type u} (q : ParameterId)
    (x : Remaining Types q) (v : Types q) : Assignment Types := by
  classical
  exact fun i => if h : i=q then h.symm ▸ v else x ⟨i,h⟩

theorem fillSlot_at {Types : ParameterId → Type u} (q : ParameterId)
    (x : Remaining Types q) (v : Types q) : fillSlot q x v q=v := by
  classical
  simp [fillSlot]

theorem fillSlot_other {Types : ParameterId → Type u} (q : ParameterId)
    (x : Remaining Types q) (v : Types q) (i : ParameterId) (hi : i≠q) :
    fillSlot q x v i=x ⟨i,hi⟩ := by
  classical
  simp [fillSlot,hi]

theorem restrict_fill {Types : ParameterId → Type u} (q : ParameterId)
    (x : Remaining Types q) (v : Types q) :
    restrictSlot q (fillSlot q x v)=x := by
  funext i
  exact fillSlot_other q x v i.val i.property

theorem fill_restrict {Types : ParameterId → Type u} (q : ParameterId)
    (x : Assignment Types) : fillSlot q (restrictSlot q x) (x q)=x := by
  classical
  funext i
  by_cases h : i=q
  · subst i; exact fillSlot_at q _ _
  · rw [fillSlot_other q _ _ i h]
    rfl

/-- Exact elimination of one original, possibly non-scalar parameter.
The producer is a real typed function, not an assumption of its existence.
Every remaining tuple gives exactly one full solution of its equation. -/
noncomputable def eliminateSlotEquiv {Types : ParameterId → Type u} (q : ParameterId)
    (producer : Remaining Types q → Types q) :
    {x : Assignment Types // x q=producer (restrictSlot q x)} ≃ Remaining Types q where
  toFun x := restrictSlot q x.val
  invFun r := ⟨fillSlot q r (producer r),by rw [fillSlot_at,restrict_fill]⟩
  left_inv x := by
    apply Subtype.ext
    change fillSlot q (restrictSlot q x.val) (producer (restrictSlot q x.val))=x.val
    rw [←x.property,fill_restrict]
  right_inv r := restrict_fill q r (producer r)

/-- Other original obligations are preserved exactly under the elimination.
If they are not proved, they remain obligations on the smaller domain. -/
theorem eliminateSlot_other_constraints {Types : ParameterId → Type u} (q : ParameterId)
    (producer : Remaining Types q → Types q) (P : Assignment Types → Prop) :
    (∃ x : Assignment Types, x q=producer (restrictSlot q x) ∧ P x) ↔
      ∃ r : Remaining Types q, P (fillSlot q r (producer r)) := by
  constructor
  · rintro ⟨x,hx,hp⟩
    refine ⟨restrictSlot q x,?_⟩
    rw [←hx,fill_restrict]
    exact hp
  · rintro ⟨r,hr⟩
    refine ⟨fillSlot q r (producer r),?_,hr⟩
    rw [fillSlot_at,restrict_fill]

/-- Concrete relation between two DIFFERENT slots with possibly distinct
types: a previously proved transformation determines the target slot.
Their IDs remain distinct even when their values are identified. -/
noncomputable def crossSlotEquiv {Types : ParameterId → Type u}
    (source target : ParameterId) (hne : source≠target)
    (T : Types source → Types target) :
    {x : Assignment Types // x target=T (x source)} ≃ Remaining Types target :=
  eliminateSlotEquiv target (fun r => T (r ⟨source,hne⟩))

#print axioms fillSlot_at
#print axioms fillSlot_other
#print axioms restrict_fill
#print axioms fill_restrict
#print axioms eliminateSlotEquiv
#print axioms eliminateSlot_other_constraints
#print axioms crossSlotEquiv
end ATK.ParametricCore
