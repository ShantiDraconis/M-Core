import Harappan.Algebra
namespace Harappan
def modified (a b : GraphicExpr) := GraphicExpr.modify a b
theorem modifier_count (a b : GraphicExpr) :
    leaves (modified a b) = leaves a + leaves b := rfl
end Harappan
