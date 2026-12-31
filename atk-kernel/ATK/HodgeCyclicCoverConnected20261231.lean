import ATK.HodgeLinearProjective20261230
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Algebra.Polynomial

open Set Topology MvPolynomial
open ATK.HodgeAnalitico ATK.HodgeOficial
open ATK.HodgeLinearProjective20261230
namespace ATK.HodgeCyclicCoverConnected20261231
noncomputable section

/-- A genuine open, closed, surjective projection over a connected base
cannot split into two clopen components if one full fiber is a singleton.
This does not assert that arbitrary finite maps have this property. -/
theorem connectedSpace_of_open_closed_singletonFiber
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [ConnectedSpace X]
    (p : E → X) (hop : IsOpenMap p) (hcl : IsClosedMap p)
    (hsurj : Function.Surjective p) (x₀ : X)
    (hfiber : ∀ a b : E, p a = x₀ → p b = x₀ → a = b) :
    ConnectedSpace E := by
  classical
  rw [connectedSpace_iff_clopen]
  refine ⟨by obtain ⟨a,_⟩ := hsurj x₀; exact ⟨a⟩,?_⟩
  intro s hs
  by_contra! h
  have hne : s.Nonempty := h.1
  have hcne : sᶜ.Nonempty := Set.nonempty_compl.mpr h.2
  have ha : p '' s = Set.univ :=
    (isClopen_iff.mp ⟨hcl s hs.1,hop s hs.2⟩).resolve_left (hne.image p).ne_empty
  have hb : p '' sᶜ = Set.univ :=
    (isClopen_iff.mp ⟨hcl sᶜ hs.compl.1,hop sᶜ hs.compl.2⟩).resolve_left
      (hcne.image p).ne_empty
  obtain ⟨a,has,hax⟩ : x₀ ∈ p '' s := ha.symm ▸ Set.mem_univ x₀
  obtain ⟨b,hbs,hbx⟩ : x₀ ∈ p '' sᶜ := hb.symm ▸ Set.mem_univ x₀
  exact hbs ((hfiber a b hax hbx) ▸ has)

/-- Exact pullback of the complex degree-d power map along any continuous
base function. The pair retains the original value and all its roots. -/
abbrev CyclicCover {X : Type*} (d : ℕ) (f : X → ℂ) :=
  {p : ℂ × X // p.1 ^ d = f p.2}

def coverProjection {X : Type*} {d : ℕ} {f : X → ℂ} :
    CyclicCover d f → X := fun p => p.1.2

theorem proper_complex_power (d : ℕ) (hd : 0 < d) :
    IsProperMap (fun z : ℂ => z ^ d) := by
  have h : 0 < Polynomial.degree ((Polynomial.X : Polynomial ℂ)^d) := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hd
  simpa [Polynomial.eval_X_pow] using Polynomial.isProperMap_eval _ h

theorem open_complex_power (d : ℕ) (hd : 0 < d) :
    IsOpenMap (fun z : ℂ => z ^ d) := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  exact (Complex.isOpenQuotientMap_pow d).isOpenMap

theorem coverProjection_surjective {X : Type*} (d : ℕ) (hd : 0 < d) (f : X → ℂ) :
    Function.Surjective (@coverProjection X d f) := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  intro x
  obtain ⟨y,hy⟩ := (Complex.isOpenQuotientMap_pow d).surjective (f x)
  exact ⟨⟨(y,x),hy⟩,rfl⟩

theorem coverProjection_closed {X : Type*} [TopologicalSpace X]
    (d : ℕ) (hd : 0 < d) (f : X → ℂ) (hf : Continuous f) :
    IsClosedMap (@coverProjection X d f) := by
  intro s hs
  let T : Set (ℂ × X) := {p | p.1 ^ d = f p.2}
  have hT : IsClosed T := isClosed_eq (continuous_fst.pow d) (hf.comp continuous_snd)
  have hS : IsClosed (Subtype.val '' s : Set (ℂ × X)) :=
    hT.isClosedMap_subtype_val s hs
  let g : ℂ × X → ℂ × X := Prod.map (fun z : ℂ => z^d) id
  have hg : IsClosedMap g := (proper_complex_power d hd).universally_closed X
  have heq : coverProjection '' s =
      (fun x => (f x,x)) ⁻¹' (g '' (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.1,⟨p,hp,rfl⟩,Prod.ext p.2 rfl⟩
    · rintro ⟨p,⟨q,hq,rfl⟩,hp⟩
      exact ⟨q,hq,congrArg Prod.snd hp⟩
  rw [heq]
  exact (hg _ hS).preimage (hf.prodMk continuous_id)

theorem coverProjection_open {X : Type*} [TopologicalSpace X]
    (d : ℕ) (hd : 0 < d) (f : X → ℂ) (hf : Continuous f) :
    IsOpenMap (@coverProjection X d f) := by
  intro s hs
  obtain ⟨S,hS,hEq⟩ := isOpen_induced_iff.mp hs
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨p,hp,rfl⟩
  have hpS : p.1 ∈ S := by
    rw [← hEq] at hp
    exact hp
  obtain ⟨U,V,hU,hV,hyU,hxV,hUV⟩ := isOpen_prod_iff.mp hS p.1.1 p.1.2 hpS
  let W := V ∩ f ⁻¹' ((fun z : ℂ => z^d) '' U)
  have hW : IsOpen W := hV.inter ((open_complex_power d hd U hU).preimage hf)
  have hpW : p.1.2 ∈ W := ⟨hxV,⟨p.1.1,hyU,p.2⟩⟩
  apply Filter.mem_of_superset (hW.mem_nhds hpW)
  intro x hx
  rcases hx with ⟨hxV,⟨y,hyU,hy⟩⟩
  let q : CyclicCover d f := ⟨(y,x),hy⟩
  have hq : q ∈ s := by
    rw [← hEq]
    exact hUV ⟨hyU,hxV⟩
  exact ⟨q,hq,rfl⟩

/-- A branch point whose value is zero has a singleton full fiber, for
every positive degree (no choice of just one sheet is used). -/
theorem coverProjection_zeroFiber {X : Type*} (d : ℕ) (hd : 0 < d)
    (f : X → ℂ) (x₀ : X) (hx : f x₀ = 0) :
    ∀ a b : CyclicCover d f, coverProjection a = x₀ →
      coverProjection b = x₀ → a = b := by
  intro a b ha hb
  have hax : a.1.2 = x₀ := ha
  have hbx : b.1.2 = x₀ := hb
  have hay : a.1.1 = 0 := by
    apply eq_zero_of_pow_eq_zero (n := d)
    rw [a.2,hax,hx]
  have hby : b.1.1 = 0 := by
    apply eq_zero_of_pow_eq_zero (n := d)
    rw [b.2,hbx,hx]
  exact Subtype.ext (Prod.ext (hay.trans hby.symm) (hax.trans hbx.symm))

theorem connected_cyclicCover {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (d : ℕ) (hd : 0 < d) (f : X → ℂ) (hf : Continuous f)
    (x₀ : X) (hx₀ : f x₀ = 0) :
    ConnectedSpace (CyclicCover d f) :=
  connectedSpace_of_open_closed_singletonFiber coverProjection
    (coverProjection_open d hd f hf) (coverProjection_closed d hd f hf)
    (coverProjection_surjective d hd f) x₀ (coverProjection_zeroFiber d hd f x₀ hx₀)

#print axioms connectedSpace_of_open_closed_singletonFiber
#print axioms proper_complex_power
#print axioms open_complex_power
#print axioms coverProjection_surjective
#print axioms coverProjection_closed
#print axioms coverProjection_open
#print axioms coverProjection_zeroFiber
#print axioms connected_cyclicCover
end
end ATK.HodgeCyclicCoverConnected20261231
