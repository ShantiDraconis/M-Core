import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
A first concrete piece of the classical topology for Hodge: affine complex
zero loci with their subspace topology and continuous polynomial maps.
This module does not identify scheme analytifications or construct cycle classes.
-/

namespace ATK.MathlibBridge.HodgeAffine

universe u v
variable {ι : Type u} {κ : Type v}

/-- Common complex zeros of a set of polynomial equations. -/
def zeroLocus (S : Set (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {x | ∀ p ∈ S, MvPolynomial.eval x p = 0}

/-- The classical topology is the subspace topology from the complex coordinates. -/
abbrev Points (S : Set (MvPolynomial ι ℂ)) := ↥(zeroLocus S)

theorem isClosed_zeroLocus (S : Set (MvPolynomial ι ℂ)) :
    IsClosed (zeroLocus S) := by
  have h : zeroLocus S =
      ⋂ p : S, {x : ι → ℂ | MvPolynomial.eval x p.val = 0} := by
    ext x
    simp only [zeroLocus, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hx p => hx p.val p.property, fun hx p hp => hx ⟨p, hp⟩⟩
  rw [h]
  exact isClosed_iInter fun p =>
    isClosed_eq (MvPolynomial.continuous_eval p.val) continuous_const

/-- A tuple of polynomials that respects the equations induces a map on complex points. -/
def polyMap {S : Set (MvPolynomial ι ℂ)} {T : Set (MvPolynomial κ ℂ)}
    (f : κ → MvPolynomial ι ℂ)
    (hf : ∀ x ∈ zeroLocus S, (fun j => MvPolynomial.eval x (f j)) ∈ zeroLocus T) :
    Points S → Points T :=
  fun x => ⟨fun j => MvPolynomial.eval x.val (f j), hf x.val x.property⟩

theorem continuous_polyMap {S : Set (MvPolynomial ι ℂ)} {T : Set (MvPolynomial κ ℂ)}
    (f : κ → MvPolynomial ι ℂ)
    (hf : ∀ x ∈ zeroLocus S, (fun j => MvPolynomial.eval x (f j)) ∈ zeroLocus T) :
    Continuous (polyMap f hf) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun j =>
    (MvPolynomial.continuous_eval (f j)).comp continuous_subtype_val

/-- On an affine complex zero locus, a principal open has its classical open topology. -/
def principalOpen {S : Set (MvPolynomial ι ℂ)} (g : MvPolynomial ι ℂ) : Set (Points S) :=
  {x | MvPolynomial.eval x.val g ≠ 0}

theorem isOpen_principalOpen {S : Set (MvPolynomial ι ℂ)} (g : MvPolynomial ι ℂ) :
    IsOpen (principalOpen (S := S) g) := by
  exact (isClosed_eq ((MvPolynomial.continuous_eval g).comp continuous_subtype_val)
    continuous_const).isOpen_compl

/-- A regular fraction is continuous on the principal open where its denominator is nonzero. -/
theorem continuous_fraction {S : Set (MvPolynomial ι ℂ)} (f g : MvPolynomial ι ℂ) :
    Continuous (fun x : ↥(principalOpen (S := S) g) =>
      MvPolynomial.eval x.val.val f / MvPolynomial.eval x.val.val g) := by
  have hc : Continuous (fun x : ↥(principalOpen (S := S) g) => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((MvPolynomial.continuous_eval f).comp hc).div₀
    ((MvPolynomial.continuous_eval g).comp hc) (fun x => x.property)

end ATK.MathlibBridge.HodgeAffine

#print axioms ATK.MathlibBridge.HodgeAffine.isClosed_zeroLocus
#print axioms ATK.MathlibBridge.HodgeAffine.continuous_polyMap
#print axioms ATK.MathlibBridge.HodgeAffine.isOpen_principalOpen
#print axioms ATK.MathlibBridge.HodgeAffine.continuous_fraction
