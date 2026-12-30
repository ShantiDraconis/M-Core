import ATK.ParametricCatalog
import ATK.ParametricTransports

/-! # Exact relation geometry before numerical identification
The six-equation specimen has two independent scalar parameters, including
the scale; the 186 catalog slots have heterogeneous types. No scalar rank
is assigned to a functional or operator slot. -/
namespace ATK.ParametricCore

@[ext] structure Six where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def Six.Valid (x : Six) : Prop :=
  x.b ≠ 0 ∧ x.a+x.b=x.c ∧ x.a*x.b=x.d ∧ x.a-x.b=x.e ∧ x.a/x.b=x.f

noncomputable def Six.ofParams (l m : ℝ) : Six :=
  ⟨l*m,m,(l+1)*m,l*m^2,(l-1)*m,l⟩

theorem Six.valid_ofParams (l m : ℝ) (hm : m≠0) : (Six.ofParams l m).Valid := by
  unfold Valid ofParams
  dsimp
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · field_simp [hm]

theorem Six.recover (x : Six) (h : x.Valid) :
    Six.ofParams x.f x.b=x := by
  rcases h with ⟨hb,hc,hd,he,hf⟩
  have ha := (div_eq_iff hb).mp hf
  apply Six.ext <;> dsimp [ofParams]
  · exact ha.symm
  · rw [←hc,ha]; ring
  · rw [←hd,ha]; ring
  · rw [←he,ha]; ring

/-- Complete parametrization: surjective AND unique in both free parameters. -/
noncomputable def sixEquiv : (ℝ × {m : ℝ // m≠0}) ≃ {x : Six // x.Valid} where
  toFun p := ⟨Six.ofParams p.1 p.2.val,Six.valid_ofParams p.1 _ p.2.property⟩
  invFun x := ⟨x.val.f,⟨x.val.b,x.property.1⟩⟩
  left_inv p := by rcases p with ⟨l,⟨m,hm⟩⟩; rfl
  right_inv x := Subtype.ext (Six.recover x.val x.property)

theorem Six.valid_iff_parameters (x : Six) :
    x.Valid ↔ ∃ l m : ℝ, m≠0 ∧ Six.ofParams l m=x := by
  constructor
  · intro h
    exact ⟨x.f,x.b,h.1,Six.recover x h⟩
  · rintro ⟨l,m,hm,rfl⟩
    exact Six.valid_ofParams l m hm

theorem Six.invariants (x : Six) (h : x.Valid) :
    x.c^2-x.e^2=4*x.d ∧
    x.f*(x.c-x.e)=x.c+x.e ∧
    x.c*(x.f-1)=x.e*(x.f+1) ∧
    x.d*(x.f+1)^2=x.f*x.c^2 := by
  obtain ⟨l,m,hm,rfl⟩ := (Six.valid_iff_parameters x).mp h
  simp only [ofParams]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Six.normalized_invariants (x : Six) (h : x.Valid) :
    x.d/x.b^2=x.f ∧ x.c/x.b=x.f+1 ∧ x.e/x.b=x.f-1 := by
  obtain ⟨l,m,hm,rfl⟩ := (Six.valid_iff_parameters x).mp h
  simp only [ofParams]
  refine ⟨?_,?_,?_⟩ <;> field_simp [hm]

/-- Two equations and the nonzero guard form the exact eliminated system
on C,D,E,F. The additional displayed invariants are consequences, not
extra independent equations. -/
def Reduced (C D E F : ℝ) : Prop :=
  C-E≠0 ∧ C^2-E^2=4*D ∧ F*(C-E)=C+E

theorem reduced_iff_exists_original (C D E F : ℝ) :
    Reduced C D E F ↔ ∃ A B : ℝ, (Six.mk A B C D E F).Valid := by
  constructor
  · rintro ⟨h0,h1,h2⟩
    refine ⟨(C+E)/2,(C-E)/2,?_⟩
    unfold Six.Valid
    dsimp
    have hb : (C-E)/2≠0 := div_ne_zero h0 (by norm_num)
    refine ⟨hb,?_,?_,?_,?_⟩
    · ring
    · nlinarith [h1]
    · ring
    · apply (div_eq_iff hb).mpr
      nlinarith [h2]
  · rintro ⟨A,B,h⟩
    have hi := Six.invariants (Six.mk A B C D E F) h
    rcases h with ⟨hb,hc,hd,he,hf⟩
    dsimp at *
    refine ⟨?_,hi.1,hi.2.1⟩
    intro h0
    apply hb
    linarith

theorem reconstructed_operands (A B C D E F : ℝ)
    (h : (Six.mk A B C D E F).Valid) :
    A=(C+E)/2 ∧ B=(C-E)/2 := by
  rcases h with ⟨_,hc,_,he,_⟩
  dsimp at hc he
  constructor <;> linarith

/-- Scaling the whole tuple, without discarding the original operands. -/
noncomputable def Six.scale (x : Six) (k : ℝ) : Six :=
  ⟨k*x.a,k*x.b,k*x.c,k^2*x.d,k*x.e,x.f⟩

theorem Six.scale_ofParams (l m k : ℝ) :
    (Six.ofParams l m).scale k=Six.ofParams l (k*m) := by
  apply Six.ext <;> simp only [scale,ofParams] <;> ring

theorem Six.valid_scale (x : Six) (h : x.Valid) (k : ℝ) (hk : k≠0) :
    (x.scale k).Valid := by
  obtain ⟨l,m,hm,rfl⟩ := (Six.valid_iff_parameters x).mp h
  rw [scale_ofParams]
  exact Six.valid_ofParams l _ (mul_ne_zero hk hm)

/-- The invariant F exactly classifies the common-scale orbit. -/
theorem Six.same_ratio_iff_scale (x y : Six) (hx : x.Valid) (hy : y.Valid) :
    x.f=y.f ↔ ∃ k : ℝ, k≠0 ∧ x.scale k=y := by
  constructor
  · intro h
    refine ⟨y.b/x.b,div_ne_zero hy.1 hx.1,?_⟩
    calc
      x.scale (y.b/x.b) = (Six.ofParams x.f x.b).scale (y.b/x.b) := by rw [Six.recover x hx]
      _ = Six.ofParams x.f (y.b/x.b*x.b) := Six.scale_ofParams _ _ _
      _ = Six.ofParams y.f y.b := by rw [h]; congr 1; field_simp [hx.1]
      _ = y := Six.recover y hy
  · rintro ⟨k,hk,he⟩
    rw [←he]
    rfl

/- Algebraic equality tests of all 15 unordered pairs of scalar coordinates.
Comparisons between physical quantities of different units require an
additional dimensional correspondence and are not asserted by these laws. -/
namespace PairEqualities
variable (l m : ℝ) (hm : m≠0)
include hm

theorem ab : (Six.ofParams l m).a=(Six.ofParams l m).b ↔ l=1 := by
  change l*m=m ↔ l=1
  constructor
  · intro h
    have hh : (l-1)*m=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hm)
  · rintro rfl; ring

theorem ac : (Six.ofParams l m).a≠(Six.ofParams l m).c := by
  change l*m≠(l+1)*m
  intro h; apply hm; linarith

theorem ad : (Six.ofParams l m).a=(Six.ofParams l m).d ↔ l=0 ∨ m=1 := by
  change l*m=l*m^2 ↔ l=0 ∨ m=1
  constructor
  · intro h
    have hh : (l*m)*(m-1)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh|hh
    · exact Or.inl ((mul_eq_zero.mp hh).resolve_right hm)
    · exact Or.inr (sub_eq_zero.mp hh)
  · rintro (rfl|rfl) <;> ring

theorem ae : (Six.ofParams l m).a≠(Six.ofParams l m).e := by
  change l*m≠(l-1)*m
  intro h; apply hm; linarith

omit hm in
theorem af : (Six.ofParams l m).a=(Six.ofParams l m).f ↔ l=0 ∨ m=1 := by
  change l*m=l ↔ l=0 ∨ m=1
  constructor
  · intro h
    have hh : l*(m-1)=0 := by nlinarith
    exact (mul_eq_zero.mp hh).imp id sub_eq_zero.mp
  · rintro (rfl|rfl) <;> ring

theorem bc : (Six.ofParams l m).b=(Six.ofParams l m).c ↔ l=0 := by
  change m=(l+1)*m ↔ l=0
  constructor
  · intro h
    have hh : l*m=0 := by nlinarith
    exact (mul_eq_zero.mp hh).resolve_right hm
  · rintro rfl; ring

theorem bd : (Six.ofParams l m).b=(Six.ofParams l m).d ↔ l*m=1 := by
  change m=l*m^2 ↔ l*m=1
  constructor
  · intro h
    have hh : (l*m-1)*m=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hm)
  · intro h
    calc m = (l*m)*m := by rw [h,one_mul]
         _ = l*m^2 := by ring

theorem be : (Six.ofParams l m).b=(Six.ofParams l m).e ↔ l=2 := by
  change m=(l-1)*m ↔ l=2
  constructor
  · intro h
    have hh : (l-2)*m=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hm)
  · rintro rfl; ring

omit hm in
theorem bf : (Six.ofParams l m).b=(Six.ofParams l m).f ↔ m=l := Iff.rfl

theorem cd : (Six.ofParams l m).c=(Six.ofParams l m).d ↔ l+1=l*m := by
  change (l+1)*m=l*m^2 ↔ l+1=l*m
  constructor
  · intro h
    have hh : (l+1-l*m)*m=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hm)
  · intro h
    calc (l+1)*m = (l*m)*m := by rw [h]
      _ = l*m^2 := by ring

theorem ce : (Six.ofParams l m).c≠(Six.ofParams l m).e := by
  change (l+1)*m≠(l-1)*m
  intro h; apply hm; linarith

omit hm in
theorem cf : (Six.ofParams l m).c=(Six.ofParams l m).f ↔ (l+1)*m=l := Iff.rfl

theorem de : (Six.ofParams l m).d=(Six.ofParams l m).e ↔ l*m=l-1 := by
  change l*m^2=(l-1)*m ↔ l*m=l-1
  constructor
  · intro h
    have hh : (l*m-(l-1))*m=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hm)
  · intro h
    calc l*m^2 = (l*m)*m := by ring
      _ = (l-1)*m := by rw [h]

omit hm in
theorem df : (Six.ofParams l m).d=(Six.ofParams l m).f ↔
    l=0 ∨ m=1 ∨ m= -1 := by
  change l*m^2=l ↔ _
  constructor
  · intro h
    have hh : l*((m-1)*(m+1))=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh|hh
    · exact Or.inl hh
    · rcases mul_eq_zero.mp hh with h1|h2
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl|rfl|rfl) <;> ring

omit hm in
theorem ef : (Six.ofParams l m).e=(Six.ofParams l m).f ↔ (l-1)*m=l := Iff.rfl
end PairEqualities

/-- Every actual ratio pair embeds into the six-coordinate system, with
both operands recovered exactly: no additional numerical selection. -/
noncomputable def RatioPair.six (p : RatioPair ℝ) : Six :=
  Six.ofParams p.value p.denominator

theorem RatioPair.six_valid (p : RatioPair ℝ) : p.six.Valid :=
  Six.valid_ofParams _ _ p.denominator_ne

theorem RatioPair.six_operands (p : RatioPair ℝ) :
    p.six.a=p.numerator ∧ p.six.b=p.denominator ∧ p.six.f=p.value := by
  refine ⟨?_,rfl,rfl⟩
  change p.numerator/p.denominator*p.denominator=p.numerator
  field_simp [p.denominator_ne]

/-- A heterogeneous constraint system on all catalog IDs. Its solution
space is not identified with a real Cartesian space by metadata alone. -/
def RelationSpace (Types : ParameterId → Type u) (I : Type v)
    (R : I → Assignment Types → Prop) : Set (Assignment Types) :=
  {x | ∀ i, R i x}

/-- Removing a relation only when the retained relations actually imply it.
This is a proof-preserving, exact reduction, not a rate of terminal proofs. -/
theorem eliminate_redundant_relation {Types : ParameterId → Type u} {I : Type v}
    (R : I → Assignment Types → Prop) (extra : Assignment Types → Prop)
    (h : ∀ x, (∀ i,R i x) → extra x) :
    RelationSpace Types I R = {x | (∀ i,R i x) ∧ extra x} := by
  ext x
  exact ⟨fun hx => ⟨hx,h x hx⟩,fun hx => hx.1⟩

/-- Rank-nullity applies only after a verified finite real coordinate model
and an actual linear map (e.g. a derivative) are supplied. This is the
dimension of its kernel, not automatically the dimension of a nonlinear
solution set near a singular point. -/
theorem scalar186_kernel_dimension {m : ℕ}
    (J : (Fin 186 → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    Module.finrank ℝ (LinearMap.ker J)=186-Module.finrank ℝ (LinearMap.range J) := by
  have h := J.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

#print axioms Six.valid_ofParams
#print axioms Six.recover
#print axioms sixEquiv
#print axioms Six.valid_iff_parameters
#print axioms Six.invariants
#print axioms Six.normalized_invariants
#print axioms reduced_iff_exists_original
#print axioms reconstructed_operands
#print axioms Six.scale_ofParams
#print axioms Six.valid_scale
#print axioms Six.same_ratio_iff_scale
#print axioms PairEqualities.ab
#print axioms PairEqualities.ac
#print axioms PairEqualities.ad
#print axioms PairEqualities.ae
#print axioms PairEqualities.af
#print axioms PairEqualities.bc
#print axioms PairEqualities.bd
#print axioms PairEqualities.be
#print axioms PairEqualities.bf
#print axioms PairEqualities.cd
#print axioms PairEqualities.ce
#print axioms PairEqualities.cf
#print axioms PairEqualities.de
#print axioms PairEqualities.df
#print axioms PairEqualities.ef
#print axioms RatioPair.six_valid
#print axioms RatioPair.six_operands
#print axioms eliminate_redundant_relation
#print axioms scalar186_kernel_dimension

end ATK.ParametricCore
