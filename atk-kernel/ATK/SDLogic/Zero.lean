import ATK.SDLogic.Logic
namespace SDLogic
def zeroClass {A : Type*} (f : A → ℝ) : Set A := {x | f x = 0}
theorem zeroClass_exact {A : Type*} (f : A → ℝ) (x : A) :
    x ∈ zeroClass f ↔ f x = 0 := Iff.rfl
end SDLogic
#print axioms SDLogic.zeroClass_exact
