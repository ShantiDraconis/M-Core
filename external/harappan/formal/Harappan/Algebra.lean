import Harappan.Operators
namespace Harappan
def CountEquivalent (a b : GraphicExpr) : Prop := leaves a = leaves b
theorem count_refl (a : GraphicExpr) : CountEquivalent a a := rfl
theorem count_symm {a b : GraphicExpr} (h : CountEquivalent a b) : CountEquivalent b a := Eq.symm h
theorem count_trans {a b c : GraphicExpr} (h : CountEquivalent a b) (k : CountEquivalent b c) : CountEquivalent a c := Eq.trans h k
theorem add_assoc_count (a b c : GraphicExpr) :
    CountEquivalent (.add (.add a b) c) (.add a (.add b c)) := by
  simp [CountEquivalent, leaves, Nat.add_assoc]
theorem fuse_comm_count (a b : GraphicExpr) :
    CountEquivalent (.fuse a b) (.fuse b a) := by
  simp [CountEquivalent, leaves, Nat.add_comm]
theorem reflect_count_equiv (a : GraphicExpr) : CountEquivalent (.reflect a) a := rfl
theorem duplicate_count_equiv (a : GraphicExpr) : CountEquivalent (.duplicate a) (.add a a) := rfl
end Harappan
