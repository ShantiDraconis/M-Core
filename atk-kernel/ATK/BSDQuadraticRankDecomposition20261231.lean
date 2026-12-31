import ATK.BSDGZKTrace
import ATK.BSDQuadraticAntiPoint20261231
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The actual signed quadratic point group splits after rationalization,
with its entire anti-invariant subgroup retained. This is not an assumed
rank-one line: the base and anti ranks are independent cardinal invariants. -/
namespace ATK.BSDQuadraticRankDecomposition
open ATK.BSDGZKTrace ATK.BSDQuadraticAntiPoint
open WeierstrassCurve WeierstrassCurve.Affine
open scoped TensorProduct

section Generic
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def antiSubgroup (s : B →+ B) : AddSubgroup B where
  carrier := {b | s b = -b}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change s x = -x at hx
    change s y = -y at hy
    change s (x+y) = -(x+y)
    rw [map_add,hx,hy]; abel
  neg_mem' := by
    intro x hx
    change s x = -x at hx
    change s (-x) = -(-x)
    rw [map_neg,hx]

/-- Integral difference is automatically an anti-point, even though
division by two is only performed later on the rationalization. -/
def difference (s : B →+ B) (hs : ∀ b, s (s b)=b) :
    B →+ antiSubgroup s where
  toFun b := ⟨b-s b, by
    change s (b-s b) = -(b-s b)
    rw [map_sub,hs,neg_sub]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by
    change (x+y)-s (x+y) = (x-s x)+(y-s y)
    rw [map_add]; abel)

/-- Integral sum map: retain the actual torsion obstruction before
rationalization. -/
def integralSignedSum (i : A →+ B) (s : B →+ B) :
    A × antiSubgroup s →+ B where
  toFun x := i x.1+x.2.val
  map_zero' := by simp
  map_add' x y := by
    change i (x.1+y.1)+(x.2.val+y.2.val) =
      (i x.1+x.2.val)+(i y.1+y.2.val)
    rw [map_add]; abel

/-- Its precise kernel is the base 2-torsion, embedded diagonally
with the negative sign in the anti-point component. -/
theorem integral_sum_kernel_exact (i : A →+ B) (s : B →+ B)
    (hii : ∀ a, s (i a)=i a) (hi : Function.Injective i)
    (x : A × antiSubgroup s) :
    integralSignedSum i s x=0 ↔
      (2:ℕ) • x.1=0 ∧ x.2.val = -i x.1 := by
  change i x.1+x.2.val=0 ↔ _
  constructor
  · intro h
    have h2 := congrArg s h
    rw [map_add,map_zero,hii,show s x.2.val = -x.2.val from x.2.property] at h2
    have hb : x.2.val = -i x.1 := eq_neg_of_add_eq_zero_right h
    refine ⟨?_,hb⟩
    apply hi
    rw [map_nsmul,map_zero,two_nsmul]
    rwa [hb,neg_neg] at h2
  · rintro ⟨_,hb⟩
    rw [hb,add_neg_cancel]

/-- Every genuine point becomes an integral sum after multiplication by
two, so the exact cokernel is killed by 2; no approximation is used. -/
theorem integral_sum_contains_double (i : A →+ B) (s : B →+ B) (t : B →+ A)
    (hs : ∀ b, s (s b)=b) (htB : ∀ b, i (t b)=b+s b) (b : B) :
    ∃ x : A × antiSubgroup s, integralSignedSum i s x=(2:ℕ) • b := by
  refine ⟨(t b,difference s hs b),?_⟩
  change i (t b)+(b-s b)=(2:ℕ) • b
  rw [htB,two_nsmul]
  abel

theorem ratMap_comp_zero (f : A →+ B) {C : Type*} [AddCommGroup C]
    (g : B →+ C) (h : ∀ a, g (f a) = 0) (x : RatPoints A) :
    ratMap g (ratMap f x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul q a => simp [h]
  | add x y hx hy => simp [hx,hy]

theorem rat_difference_right (s : B →+ B) (hs : ∀ b, s (s b)=b)
    (v : RatPoints B) :
    ratMap (antiSubgroup s).subtype (ratMap (difference s hs) v) = v-ratMap s v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul q b =>
    simp only [ratMap_tmul]
    change q ⊗ₜ[ℤ] (b-s b) = q ⊗ₜ[ℤ] b - q ⊗ₜ[ℤ] s b
    rw [TensorProduct.tmul_sub]
  | add v w hv hw =>
    simp only [map_add,hv,hw]
    abel

/-- Exact isomorphism, preserving both signed components, not merely a
numerical rank identity. The cross traces vanish by torsion-free
rationalization, not by discarding the integral 2-torsion. -/
noncomputable def signedRationalDecomposition
    (i : A →+ B) (s : B →+ B) (t : B →+ A)
    (hii : ∀ a, s (i a)=i a)
    (hs : ∀ b, s (s b)=b)
    (htA : ∀ a, t (i a)=a+a)
    (htB : ∀ b, i (t b)=b+s b)
    (hi : Function.Injective i) :
    RatPoints B ≃ₗ[ℚ] RatPoints A × RatPoints (antiSubgroup s) := by
  let j := (antiSubgroup s).subtype
  let d := difference s hs
  have hdt (a : antiSubgroup s) : d (j a)=a+a := by
    apply Subtype.ext
    change a.val-s a.val=a.val+a.val
    rw [show s a.val = -a.val from a.property, sub_neg_eq_add]
  have hti (a : A) : d (i a)=0 := by
    apply Subtype.ext
    change i a-s (i a)=0
    rw [hii,sub_self]
  have htj (a : antiSubgroup s) : t (j a)=0 := by
    apply hi
    rw [htB,map_zero]
    change a.val+s a.val=0
    rw [show s a.val = -a.val from a.property,add_neg_cancel]
  let L : RatPoints A × RatPoints (antiSubgroup s) →ₗ[ℚ] RatPoints B :=
    (ratMap i).comp (LinearMap.fst ℚ _ _) + (ratMap j).comp (LinearMap.snd ℚ _ _)
  have hL (x : RatPoints A × RatPoints (antiSubgroup s)) :
      L x = ratMap i x.1+ratMap j x.2 := rfl
  have hsurj : Function.Surjective L := by
    intro v
    refine ⟨((1/2:ℚ) • ratMap t v, (1/2:ℚ) • ratMap d v),?_⟩
    rw [hL,map_smul,map_smul,rational_trace_right i s t htB]
    change (1/2:ℚ) • (v+ratMap s v)+(1/2:ℚ) •
      ratMap (antiSubgroup s).subtype (ratMap (difference s hs) v)=v
    rw [rat_difference_right s hs,←smul_add]
    rw [show v+ratMap s v+(v-ratMap s v)=v+v by abel,←two_smul ℚ v,smul_smul]
    norm_num
  have hinj : Function.Injective L := by
    intro x y hxy
    have hzero : L (x-y)=0 := by rw [map_sub,hxy,sub_self]
    let z := x-y
    change L z=0 at hzero
    rw [hL] at hzero
    have ht : ratMap t (ratMap i z.1+ratMap j z.2)=0 := by rw [hzero,map_zero]
    rw [map_add,rational_trace_left i t htA,ratMap_comp_zero j t htj,add_zero] at ht
    have hz1 : z.1=0 := by
      have h : (2:ℚ) • z.1=0 := by simpa only [two_smul] using ht
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    have hz2 : z.2=0 := by
      rw [hz1,map_zero,zero_add] at hzero
      have h : ratMap j z.2 = ratMap j 0 := by simpa using hzero
      exact rational_injective j d hdt h
    apply sub_eq_zero.mp
    exact Prod.ext hz1 hz2
  exact (LinearEquiv.ofBijective L ⟨hinj,hsurj⟩).symm

end Generic

/-- Construct the actual anti-point group decomposition for a quadratic
extension, using the original fixed-point and trace producers. -/
noncomputable def actualQuadraticDecomposition (W : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [Algebra ℚ K] [IsGalois ℚ K] [DecidableEq K]
    (σ : K ≃ₐ[ℚ] K)
    (hg : ∀ τ : K ≃ₐ[ℚ] K, τ = 1 ∨ τ = σ) :
    RatPoints (W.baseChange K).toAffine.Point ≃ₗ[ℚ]
      RatPoints W.toAffine.Point ×
        RatPoints (antiSubgroup (Point.map (W' := W) (σ : K →ₐ[ℚ] K))) := by
  let i := Point.baseChange (W' := W) ℚ K
  let s := Point.map (W' := W) (σ : K →ₐ[ℚ] K)
  have hi : Function.Injective i := Point.map_injective _
  have hii : ∀ a, s (i a)=i a := fun a =>
    Point.map_baseChange (W' := W) (F := ℚ) (K := K) (L := K) (σ : K →ₐ[ℚ] K) a
  have hs : ∀ b, s (s b)=b := by
    intro b
    have hc : (σ : K →ₐ[ℚ] K).comp (σ : K →ₐ[ℚ] K) = AlgHom.id ℚ K := by
      ext x
      exact involution_of_two_automorphisms K σ hg x
    change Point.map (W' := W) (σ : K →ₐ[ℚ] K)
      (Point.map (W' := W) (σ : K →ₐ[ℚ] K) b) = b
    rw [Point.map_map,hc]
    cases b <;> rfl
  have hfix : ∀ b, s b=b → ∃ a, i a=b := by
    intro b hb
    apply fixed_points_rational W K b
    intro τ
    rcases hg τ with rfl | rfl
    · cases b <;> rfl
    · exact hb
  classical
  let h := exists_trace i s hi hii hs hfix
  exact signedRationalDecomposition i s h.choose hii hs h.choose_spec.1 h.choose_spec.2 hi

/-- Exact rank sum at the cardinal level, without silently coercing an
infinite extension rank to zero. -/
theorem actualQuadratic_rank_sum (W : WeierstrassCurve ℚ)
    (K : Type) [Field K] [Algebra ℚ K] [IsGalois ℚ K] [DecidableEq K]
    (σ : K ≃ₐ[ℚ] K)
    (hg : ∀ τ : K ≃ₐ[ℚ] K, τ = 1 ∨ τ = σ) :
    Module.rank ℚ (RatPoints (W.baseChange K).toAffine.Point) =
      Module.rank ℚ (RatPoints W.toAffine.Point) +
      Module.rank ℚ (RatPoints (antiSubgroup (Point.map (W' := W) (σ : K →ₐ[ℚ] K)))) := by
  rw [(actualQuadraticDecomposition W K σ hg).rank_eq, rank_prod']

set_option pp.fullNames true
#print axioms antiSubgroup
#print axioms difference
#print axioms integralSignedSum
#print axioms integral_sum_kernel_exact
#print axioms integral_sum_contains_double
#print axioms ratMap_comp_zero
#print axioms rat_difference_right
#print axioms signedRationalDecomposition
#print axioms actualQuadraticDecomposition
#print axioms actualQuadratic_rank_sum
end ATK.BSDQuadraticRankDecomposition
