import ATK.N6CenteredCopies
import ATK.N6ConjugateMultiplicity

open Complex
namespace ATK.N6MultiplicityActions

variable (Z : Set ℂ)

/-- An involution preserving the zero set gives an actual permutation of
the subtype of roots, not just a map on the ambient plane. -/
def rootEquiv (f : ℂ → ℂ) (hZ : ∀ z ∈ Z, f z ∈ Z)
    (hinv : Function.Involutive f) : Z ≃ Z where
  toFun z := ⟨f z, hZ _ z.property⟩
  invFun z := ⟨f z, hZ _ z.property⟩
  left_inv z := Subtype.ext (hinv z)
  right_inv z := Subtype.ext (hinv z)

theorem rootEquiv_apply (f : ℂ → ℂ) (hZ : ∀ z ∈ Z, f z ∈ Z)
    (hinv : Function.Involutive f) (z : Z) :
    ((rootEquiv Z f hZ hinv z : Z) : ℂ) = f z := rfl

/-- On the exact height cut, symmetric copies preserve membership even
when an involution has fixed points or coincident orbit representatives. -/
theorem height_cut_stable (m : Z → ℕ) (e : Z ≃ Z)
    (hm : ∀ z, m z = m (e z))
    (hh : ∀ z, |((e z : Z) : ℂ).im| = |(z : ℂ).im|)
    (T : ℝ) (S : Finset Z)
    (hS : ∀ z, z ∈ S ↔ |(z : ℂ).im| ≤ T)
    (q : Σ z, Fin (m z)) :
    q ∈ S.sigma (fun _ => Finset.univ) ↔
      ATK.N6CenteredProduct.liftCopies m e hm q ∈ S.sigma (fun _ => Finset.univ) := by
  apply ATK.N6CenteredProduct.liftCopies_mem
  intro z
  rw [hS, hS, hh]

theorem reflection_height (z : ℂ) : |(1-z).im| = |z.im| := by simp

theorem torcao_height (z : ℂ) : |(1-(starRingEnd ℂ) z).im| = |z.im| := by simp

theorem reflection_center (z : ℂ) : (1-z)-(1/2 : ℂ) = -(z-(1/2 : ℂ)) := by ring

theorem torcao_involutive : Function.Involutive (fun z : ℂ => 1-(starRingEnd ℂ) z) := by
  intro z
  simp

theorem reflection_involutive : Function.Involutive (fun z : ℂ => 1-z) := by
  intro z
  ring

/-- Lift reflection and torcao simultaneously, using only two exact
symmetries of the original zero set and their multiplicities. -/
theorem centered_copy_actions
    (m : Z → ℕ)
    (hrZ : ∀ z ∈ Z, 1-z ∈ Z)
    (htZ : ∀ z ∈ Z, 1-(starRingEnd ℂ) z ∈ Z)
    (hrm : ∀ z : Z, m z = m ⟨1-z, hrZ _ z.property⟩)
    (htm : ∀ z : Z, m z = m ⟨1-(starRingEnd ℂ) z, htZ _ z.property⟩)
    (S : ℕ → Finset Z) (T : ℕ → ℝ)
    (hS : ∀ n z, z ∈ S n ↔ |(z : ℂ).im| ≤ T n) :
    ∃ e f : (Σ z, Fin (m z)) ≃ (Σ z, Fin (m z)),
      (∀ n q, q ∈ (S n).sigma (fun _ => Finset.univ) ↔
        e q ∈ (S n).sigma (fun _ => Finset.univ)) ∧
      (∀ n q, q ∈ (S n).sigma (fun _ => Finset.univ) ↔
        f q ∈ (S n).sigma (fun _ => Finset.univ)) ∧
      (∀ q, ((e q).1 : ℂ) = 1 - (q.1 : ℂ)) ∧
      (∀ q, (((f q).1 : ℂ)-(1/2 : ℂ))/I =
        (starRingEnd ℂ) (((q.1 : ℂ)-(1/2 : ℂ))/I)) := by
  let e₀ := rootEquiv Z (fun z => 1-z) hrZ reflection_involutive
  let f₀ := rootEquiv Z (fun z => 1-(starRingEnd ℂ) z) htZ torcao_involutive
  let e := ATK.N6CenteredProduct.liftCopies m e₀ hrm
  let f := ATK.N6CenteredProduct.liftCopies m f₀ htm
  refine ⟨e,f,?_,?_,?_,?_⟩
  · intro n q
    exact height_cut_stable Z m e₀ hrm (fun z => reflection_height z) (T n) (S n) (hS n) q
  · intro n q
    exact height_cut_stable Z m f₀ htm (fun z => torcao_height z) (T n) (S n) (hS n) q
  · intro q
    rfl
  · intro q
    exact ATK.N6CenteredProduct.centered_torcao q.1

end ATK.N6MultiplicityActions
#print axioms ATK.N6MultiplicityActions.rootEquiv
#print axioms ATK.N6MultiplicityActions.rootEquiv_apply
#print axioms ATK.N6MultiplicityActions.height_cut_stable
#print axioms ATK.N6MultiplicityActions.reflection_height
#print axioms ATK.N6MultiplicityActions.torcao_height
#print axioms ATK.N6MultiplicityActions.reflection_center
#print axioms ATK.N6MultiplicityActions.torcao_involutive
#print axioms ATK.N6MultiplicityActions.reflection_involutive
#print axioms ATK.N6MultiplicityActions.centered_copy_actions
