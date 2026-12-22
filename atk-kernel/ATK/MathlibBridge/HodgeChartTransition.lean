import ATK.MathlibBridge.HodgeAffine

namespace ATK.MathlibBridge.HodgeChartTransition
open ATK.MathlibBridge.HodgeAffine
universe u v
variable {ι : Type u} {κ : Type v}

/-- A rational chart map on a common principal open, respecting target equations. -/
noncomputable def rationalMap {S : Set (MvPolynomial ι ℂ)} {T : Set (MvPolynomial κ ℂ)}
    (f : κ → MvPolynomial ι ℂ) (g : MvPolynomial ι ℂ)
    (hf : ∀ x : ↥(principalOpen (S := S) g),
      (fun j => MvPolynomial.eval x.val.val (f j) /
        MvPolynomial.eval x.val.val g) ∈ zeroLocus T) :
    ↥(principalOpen (S := S) g) → Points T :=
  fun x => ⟨fun j => MvPolynomial.eval x.val.val (f j) /
    MvPolynomial.eval x.val.val g, hf x⟩

theorem continuous_rationalMap {S : Set (MvPolynomial ι ℂ)} {T : Set (MvPolynomial κ ℂ)}
    (f : κ → MvPolynomial ι ℂ) (g : MvPolynomial ι ℂ)
    (hf : ∀ x : ↥(principalOpen (S := S) g),
      (fun j => MvPolynomial.eval x.val.val (f j) /
        MvPolynomial.eval x.val.val g) ∈ zeroLocus T) :
    Continuous (rationalMap f g hf) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun j => continuous_fraction (S := S) (f j) g

end ATK.MathlibBridge.HodgeChartTransition

#print axioms ATK.MathlibBridge.HodgeChartTransition.continuous_rationalMap
