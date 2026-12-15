import Mathlib
namespace MCNF.Semiotics
variable {S X C : Type*}
def Equivalent (I : C → S → X) (c : C) (a b : S) : Prop := I c a = I c b
theorem equiv_refl (I : C → S → X) (c : C) (a : S) : Equivalent I c a a := rfl
theorem equiv_symm (I : C → S → X) (c : C) (a b : S) (h : Equivalent I c a b) : Equivalent I c b a := h.symm
theorem equiv_trans (I : C → S → X) (c : C) (a b d : S) (h : Equivalent I c a b) (k : Equivalent I c b d) : Equivalent I c a d := h.trans k
def Error [MetricSpace X] (I : C → S → X) (c : C) (a b : S) : ℝ := dist (I c a) (I c b)
theorem error_zero_iff [MetricSpace X] (I : C → S → X) (c : C) (a b : S) : Error I c a b = 0 ↔ Equivalent I c a b := by
  exact dist_eq_zero
theorem error_triangle [MetricSpace X] (I : C → S → X) (c : C) (a b d : S) : Error I c a d ≤ Error I c a b + Error I c b d := dist_triangle _ _ _
theorem tolerance_comp [MetricSpace X] (I : C → S → X) (c : C) (a b d : S) (u v : ℝ) (h : Error I c a b ≤ u) (k : Error I c b d ≤ v) : Error I c a d ≤ u + v :=
  le_trans (error_triangle I c a b d) (add_le_add h k)
#print axioms equiv_refl
#print axioms equiv_symm
#print axioms equiv_trans
#print axioms error_zero_iff
#print axioms error_triangle
#print axioms tolerance_comp
end MCNF.Semiotics
