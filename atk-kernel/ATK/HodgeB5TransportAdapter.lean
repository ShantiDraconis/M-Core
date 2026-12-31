import ATK.HodgeLefschetzTransport

/-!
Exact adapter to historical HodgeModel. The conditional near-top and spanning
cases expose distinct geometric providers; they do not prove B5 for the bare
or a faithful geometric model. The original producer field remains unresolved
until the actual geometric implementations discharge these parameters.
-/

namespace ATK.HodgeB5TransportAdapter
open ATK.Conditional.Hodge
open ATK.HodgeLefschetzTransport

universe u v w
variable {M : HodgeModel.{u,v}} {X : M.Variety} {p : ℕ}

section NearTop
variable [AddCommGroup (M.Class X 1)] [Module ℚ (M.Class X 1)]
  [AddCommGroup (M.Class X p)] [Module ℚ (M.Class X p)]
variable {DC TC ZD ZT : Type w}
  [AddCommGroup DC] [Module ℂ DC] [AddCommGroup TC] [Module ℂ TC]
  [AddCommGroup ZD] [Module ℚ ZD] [AddCommGroup ZT] [Module ℚ ZT]

/-- For the actual class type in the historical consumer, the stated
hard-Lefschetz and cycle-class squares convert the divisor theorem to the
near-top theorem. This specializes to p=d−1 after geometry proves the
transport by the power d−2 of an ample divisor. -/
theorem near_top_of_lefschetz
    (Lq : M.Class X 1 ≃ₗ[ℚ] M.Class X p) (Lc : DC ≃ₗ[ℂ] TC)
    (incD : M.Class X 1 → DC) (incT : M.Class X p → TC)
    (HD RD : Submodule ℂ DC) (HT RT : Submodule ℂ TC)
    (hs : HD ⊔ RD = ⊤) (hd : Disjoint HT RT)
    (hH : ∀ x ∈ HD, Lc x ∈ HT) (hR : ∀ x ∈ RD, Lc x ∈ RT)
    (hcomm : ∀ x, Lc (incD x) = incT (Lq x))
    (I : ZD →ₗ[ℚ] ZT)
    (clD : ZD →ₗ[ℚ] M.Class X 1) (clT : ZT →ₗ[ℚ] M.Class X p)
    (hcl : ∀ z, clT (I z) = Lq (clD z))
    (lowHodge : ∀ x : M.Class X 1, M.IsHodge x ↔ incD x ∈ HD)
    (highHodge : ∀ x : M.Class X p, M.IsHodge x ↔ incT x ∈ HT)
    (lowAlg : ∀ x : M.Class X 1, M.IsAlgebraic x → ∃ z, clD z = x)
    (highAlg : ∀ x : M.Class X p, (∃ z, clT z = x) → M.IsAlgebraic x)
    (divisor : ∀ x : M.Class X 1, M.IsHodge x → M.IsAlgebraic x) :
    ∀ a : M.Class X p, M.IsHodge a → M.IsAlgebraic a := by
  intro a ha
  apply highAlg
  exact near_top_cycle Lq Lc incD incT HD RD HT RT hs hd hH hR hcomm
    I clD clT hcl (fun x hx => lowAlg x (divisor x ((lowHodge x).mpr hx)))
    ((highHodge a).mp ha)

end NearTop

/-- If geometric component or point cycle classes span, the exact original
algebraicity predicate follows. Unlike an assumption of universal algebraicity,
this requires only that a spanning set be represented by cycles. -/
theorem algebraic_of_spanning_cycle_classes
    [AddCommGroup (M.Class X p)] [Module ℚ (M.Class X p)]
    {Z : Type w} [AddCommGroup Z] [Module ℚ Z]
    (cl : Z →ₗ[ℚ] M.Class X p)
    (S : Set (M.Class X p)) (hS : Submodule.span ℚ S = ⊤)
    (hcl : ∀ a ∈ S, ∃ z, cl z = a)
    (hrealization : ∀ z, M.IsAlgebraic (cl z)) :
    ∀ a : M.Class X p, M.IsAlgebraic a := by
  intro a
  obtain ⟨z, hz⟩ := cycle_classes_span cl S hS hcl a
  rw [← hz]
  exact hrealization z

/-- A nonzero-dimensional rational cohomology isomorphism and complete source
cycle production alone do not imply target realization. This is an algebraic
counterexample to dropping compatibility of the cycle-class square, not to
hard Lefschetz or Hodge. -/
theorem lefschetz_without_cycle_square_insufficient :
    ∃ (L : ℚ ≃ₗ[ℚ] ℚ) (clD clT : ℚ →ₗ[ℚ] ℚ),
      Function.Surjective clD ∧ ∃ a : ℚ,
        (∃ z, L (clD z) = a) ∧ ¬ ∃ z, clT z = a := by
  refine ⟨LinearEquiv.refl ℚ ℚ, LinearMap.id, 0, ?_, 1, ?_, ?_⟩
  · exact fun a => ⟨a, rfl⟩
  · exact ⟨1, rfl⟩
  · simp

end ATK.HodgeB5TransportAdapter

#print axioms ATK.HodgeB5TransportAdapter.near_top_of_lefschetz
#print axioms ATK.HodgeB5TransportAdapter.algebraic_of_spanning_cycle_classes
#print axioms ATK.HodgeB5TransportAdapter.lefschetz_without_cycle_square_insufficient
