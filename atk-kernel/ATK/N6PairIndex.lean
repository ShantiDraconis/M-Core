import ATK.N6HadamardPairTransport
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group

open Complex Filter Topology
noncomputable section
namespace ATK.N6PairIndex

/-- A fixed-point-free involution reversing a nonzero height partitions the
entire index (including multiplicity) into positive representatives and a flag. -/
def pairIndex {α : Type*} (r : α → α) (v : α → ℝ)
    (hr : Function.Involutive r) (hv : ∀ a, v (r a) = -v a)
    (hn : ∀ a, v a ≠ 0) : ({a : α // 0 < v a} × Bool) ≃ α := by
  classical
  let f : ({a : α // 0 < v a} × Bool) → α := fun p =>
    if p.2 then r p.1.val else p.1.val
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    rcases p with ⟨p,b⟩
    rcases q with ⟨q,c⟩
    cases b <;> cases c
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact Prod.ext (Subtype.ext h) rfl
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      have hh := congrArg v h
      rw [hv] at hh
      linarith [p.property,q.property]
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      have hh := congrArg v h
      rw [hv] at hh
      linarith [p.property,q.property]
    · simp only [f, ↓reduceIte] at h
      exact Prod.ext (Subtype.ext (hr.injective h)) rfl
  · intro a
    by_cases h : 0 < v a
    · exact ⟨(⟨a,h⟩,false),rfl⟩
    · have hneg : v a < 0 := lt_of_le_of_ne (le_of_not_gt h) (hn a)
      have hp : 0 < v (r a) := by rw [hv]; linarith
      exact ⟨(⟨r a,hp⟩,true),hr a⟩

theorem pairIndex_false {α : Type*} (r : α → α) (v : α → ℝ)
    (hr : Function.Involutive r) (hv : ∀ a, v (r a) = -v a)
    (hn : ∀ a, v a ≠ 0) (p : {a : α // 0 < v a}) :
    pairIndex r v hr hv hn (p,false) = p.val := rfl

theorem pairIndex_true {α : Type*} (r : α → α) (v : α → ℝ)
    (hr : Function.Involutive r) (hv : ∀ a, v (r a) = -v a)
    (hn : ∀ a, v a ≠ 0) (p : {a : α // 0 < v a}) :
    pairIndex r v hr hv hn (p,true) = r p.val := rfl

/-- Reindexing and grouping the normalized product is exact; no estimate
or rearrangement of a conditionally convergent series is used. -/
theorem paired_quotient_hasProd {α ι : Type*} (e : ι × Bool ≃ α)
    (F G : α → ℂ) (a b : ℂ) (hF : HasProd F a) (hG : HasProd G b) (hb : b ≠ 0) :
    HasProd (fun i => (F (e (i,false))/G (e (i,false))) *
      (F (e (i,true))/G (e (i,true)))) (a/b) := by
  have h := e.hasProd_iff.mpr (hF.div₀ hG hb)
  apply h.prod_fiberwise
  intro i
  have hp := hasProd_fintype (fun j : Bool => F (e (i,j))/G (e (i,j)))
  rw [Fintype.prod_bool] at hp
  rw [mul_comm]
  exact hp


/-- Full centered Hadamard product once the genuine zero multiset is
supplied with its reflection involution. The paired limit is derived,
not taken as a separate hypothesis. -/
theorem centered_from_involution {α : Type*}
    (ρ : α → ℂ) (r : α → α) (hr : Function.Involutive r)
    (href : ∀ a, ρ (r a) = 1-ρ a)
    (him : ∀ a, (ρ a).im ≠ 0)
    (hnz : ∀ a, ρ a ≠ 0) (h1 : ∀ a, ρ a ≠ 1) (hc : ∀ a, ρ a ≠ 1/2)
    (hsum : Summable (fun p : {a : α // 0 < (ρ a).im} => ‖(ρ p.val)⁻¹‖^2))
    (F P : ℂ → ℂ) (A B : ℂ)
    (hprod : ∀ s, HasProd (fun a => ATK.N6HadamardPairTransport.E1 (s/ρ a)) (P s))
    (hP0 : P (1/2) ≠ 0)
    (hF : DifferentiableAt ℂ F 0) (hFe : ∀ z, F (-z)=F z)
    (hfact : ∀ z, F z = Complex.exp (A+B*z)*(P (1/2+z)/P (1/2))) :
    ∀ z, F z = Complex.exp A *
      (∏' p : {a : α // 0 < (ρ a).im}, (1-(z/(ρ p.val-1/2))^2)) := by
  have hv : ∀ a, (ρ (r a)).im = -(ρ a).im := by
    intro a
    rw [href]
    simp
  let e := pairIndex r (fun a => (ρ a).im) hr hv him
  apply ATK.N6HadamardPairTransport.centered_product_of_paired_limit
    (fun p : {a : α // 0 < (ρ a).im} => ρ p.val)
    F (fun z => P (1/2+z)/P (1/2)) A B
    (fun p => hnz p.val) (fun p => h1 p.val) (fun p => hc p.val)
    hsum hF hFe hfact
  intro z
  have h := paired_quotient_hasProd e
    (fun a => ATK.N6HadamardPairTransport.E1 ((1/2+z)/ρ a))
    (fun a => ATK.N6HadamardPairTransport.E1 ((1/2)/ρ a))
    (P (1/2+z)) (P (1/2)) (hprod _) (hprod _) hP0
  have h' : HasProd (fun p : {a : α // 0 < (ρ a).im} =>
      ATK.N6HadamardPairTransport.E1 ((1/2+z)/ρ p.val) /
        ATK.N6HadamardPairTransport.E1 ((1/2)/ρ p.val) *
      (ATK.N6HadamardPairTransport.E1 ((1/2+z)/(1-ρ p.val)) /
        ATK.N6HadamardPairTransport.E1 ((1/2)/(1-ρ p.val))))
        (P (1/2+z)/P (1/2)) := by
    simpa only [e,pairIndex_false,pairIndex_true,href] using h
  exact h'

end ATK.N6PairIndex
#print axioms ATK.N6PairIndex.pairIndex
#print axioms ATK.N6PairIndex.pairIndex_false
#print axioms ATK.N6PairIndex.pairIndex_true
#print axioms ATK.N6PairIndex.paired_quotient_hasProd

#print axioms ATK.N6PairIndex.centered_from_involution
