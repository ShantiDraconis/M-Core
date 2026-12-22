import Harappan.Graphemes
namespace Harappan
-- Abstract syntax preserves construction history, not geometric equivalence.
inductive GraphicExpr where
  | atom : GraphicTemplate → GraphicExpr
  | add : GraphicExpr → GraphicExpr → GraphicExpr
  | fuse : GraphicExpr → GraphicExpr → GraphicExpr
  | reflect : GraphicExpr → GraphicExpr
  | invert : GraphicExpr → GraphicExpr
  | duplicate : GraphicExpr → GraphicExpr
  | link : GraphicExpr → GraphicExpr → GraphicExpr
  | modify : GraphicExpr → GraphicExpr → GraphicExpr
  deriving Repr

def leaves : GraphicExpr → Nat
  | .atom _ => 1
  | .add a b | .fuse a b | .link a b | .modify a b => leaves a + leaves b
  | .reflect a | .invert a => leaves a
  | .duplicate a => leaves a + leaves a

def repeatToken (a : GraphicExpr) : List GraphicExpr := [a,a]
theorem reflection_count (a : GraphicExpr) : leaves (.reflect a) = leaves a := rfl
theorem inversion_count (a : GraphicExpr) : leaves (.invert a) = leaves a := rfl
theorem duplication_count (a : GraphicExpr) : leaves (.duplicate a) = leaves a + leaves a := rfl
theorem fusion_count (a b : GraphicExpr) : leaves (.fuse a b) = leaves a + leaves b := rfl
theorem repetition_tokens (a : GraphicExpr) : (repeatToken a).length = 2 := rfl
theorem bound_duplicate_tokens (a : GraphicExpr) : ([GraphicExpr.duplicate a] : List GraphicExpr).length = 1 := rfl
end Harappan
