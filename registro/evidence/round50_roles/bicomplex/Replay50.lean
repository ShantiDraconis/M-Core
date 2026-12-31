import Formal.ProofMap
import Lean

namespace BicomplexRiemann.Replay50
open BicomplexRiemann

-- The two actual consumer signatures, quantified over the same nine cases.
theorem registry_exact (d : ApplicationBridge) : bridgeCoordinates d = (3,7) :=
  ProofMap.all_registered_applications_have_the_assigned_pair d

theorem all_cases_exact : ∀ d : ApplicationBridge, bridgeCoordinates d = (3,7) :=
  bridge_coordinates_are_three_and_seven

-- Material four-coordinate representation over Int.  The imaginary projections
-- have opposite signs on j because i*j = k and k=±1 in the two components.
def plus (x : BC) : Int × Int := (x.re + x.kPart, x.iPart - x.jPart)
def minus (x : BC) : Int × Int := (x.re - x.kPart, x.iPart + x.jPart)

theorem projection_injective {x y : BC} (hp : plus x = plus y)
    (hm : minus x = minus y) : x = y := by
  cases x with
  | mk r i j k =>
    cases y with
    | mk r' i' j' k' =>
      simp only [plus, minus, Prod.mk.injEq] at hp hm
      have hr : r = r' := by omega
      have hi : i = i' := by omega
      have hj : j = j' := by omega
      have hk : k = k' := by omega
      cases hr; cases hi; cases hj; cases hk; rfl

theorem reconstruct_twice (x : BC) :
    (plus x).1 + (minus x).1 = 2*x.re ∧
    (plus x).2 + (minus x).2 = 2*x.iPart ∧
    (minus x).2 - (plus x).2 = 2*x.jPart ∧
    (plus x).1 - (minus x).1 = 2*x.kPart := by
  simp only [plus, minus]
  omega

theorem zero_iff_projections (x : BC) :
    x = zero ↔ plus x = (0,0) ∧ minus x = (0,0) := by
  constructor
  · rintro rfl; decide
  · rintro ⟨hp,hm⟩
    exact projection_injective (y := zero) hp hm

def cmul (a b : Int × Int) : Int × Int :=
  (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)

theorem plus_mul (x y : BC) : plus (mul x y) = cmul (plus x) (plus y) := by
  simp only [plus, mul, cmul, Prod.mk.injEq]
  constructor <;> grind

theorem minus_mul (x y : BC) : minus (mul x y) = cmul (minus x) (minus y) := by
  simp only [minus, mul, cmul, Prod.mk.injEq]
  constructor <;> grind

def pairNormSq (a : Int × Int) : Int := a.1*a.1 + a.2*a.2

theorem norm_mul (a b : Int × Int) :
    pairNormSq (cmul a b) = pairNormSq a * pairNormSq b := by
  simp only [pairNormSq, cmul]
  grind

theorem norm_zero_iff (a : Int × Int) : pairNormSq a = 0 ↔ a = (0,0) := by
  rcases a with ⟨x,y⟩
  simp only [pairNormSq, Prod.mk.injEq]
  constructor
  · intro h
    have hx : 0 ≤ x*x := by
      by_cases h : 0 ≤ x
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hy : 0 ≤ y*y := by
      by_cases h : 0 ≤ y
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hxx : x*x = 0 := by omega
    have hyy : y*y = 0 := by omega
    exact ⟨(Int.mul_eq_zero.mp hxx).elim id id, (Int.mul_eq_zero.mp hyy).elim id id⟩
  · rintro ⟨rfl,rfl⟩; decide

theorem product_zero_iff (a b : Int × Int) : cmul a b = (0,0) ↔ a = (0,0) ∨ b = (0,0) := by
  constructor
  · intro h
    have h2 : pairNormSq a * pairNormSq b = 0 := by
      rw [← norm_mul, h]; decide
    rcases Int.mul_eq_zero.mp h2 with ha | hb
    · exact Or.inl ((norm_zero_iff a).mp ha)
    · exact Or.inr ((norm_zero_iff b).mp hb)
  · rintro (rfl | rfl) <;> simp [cmul]

theorem zero_divisor_iff (x : BC) :
    (∃ y : BC, y ≠ zero ∧ mul x y = zero) ↔ plus x = (0,0) ∨ minus x = (0,0) := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    apply Classical.byContradiction
    intro h
    have hp : cmul (plus x) (plus y) = (0,0) := by rw [← plus_mul, hxy]; decide
    have hm : cmul (minus x) (minus y) = (0,0) := by rw [← minus_mul, hxy]; decide
    have hy1 : plus y = (0,0) := ((product_zero_iff _ _).mp hp).resolve_left (fun hx => h (Or.inl hx))
    have hy2 : minus y = (0,0) := ((product_zero_iff _ _).mp hm).resolve_left (fun hx => h (Or.inr hx))
    exact hy ((zero_iff_projections y).mpr ⟨hy1,hy2⟩)
  · rintro (hp | hm)
    · refine ⟨add one basisK, one_add_k_ne_zero, (zero_iff_projections _).mpr ⟨?_,?_⟩⟩
      · rw [plus_mul, hp]; simp [cmul]
      · rw [minus_mul, show minus (add one basisK) = (0,0) by decide]; simp [cmul]
    · refine ⟨sub one basisK, one_sub_k_ne_zero, (zero_iff_projections _).mpr ⟨?_,?_⟩⟩
      · rw [plus_mul, show plus (sub one basisK) = (0,0) by decide]; simp [cmul]
      · rw [minus_mul, hm]; simp [cmul]

-- The fixed registry carries no information that identifies which application
-- was selected.  This is a genuine obstruction to reversing its mapping.
theorem registry_not_injective :
    ¬ Function.Injective bridgeCoordinates := by
  intro h
  have e : ApplicationBridge.belousovZhabotinsky = ApplicationBridge.sirEpidemic :=
    h ((registry_exact _).trans (registry_exact _).symm)
  cases e

end BicomplexRiemann.Replay50
#print axioms BicomplexRiemann.Replay50.registry_exact
#print axioms BicomplexRiemann.Replay50.all_cases_exact
#print axioms BicomplexRiemann.Replay50.projection_injective
#print axioms BicomplexRiemann.Replay50.reconstruct_twice
#print axioms BicomplexRiemann.Replay50.zero_iff_projections
#print axioms BicomplexRiemann.Replay50.registry_not_injective
#print axioms BicomplexRiemann.Replay50.plus_mul
#print axioms BicomplexRiemann.Replay50.minus_mul
#print axioms BicomplexRiemann.Replay50.norm_mul
#print axioms BicomplexRiemann.Replay50.norm_zero_iff
#print axioms BicomplexRiemann.Replay50.product_zero_iff
#print axioms BicomplexRiemann.Replay50.zero_divisor_iff
