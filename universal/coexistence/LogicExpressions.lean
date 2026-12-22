import ExtendedLogic
namespace LogicExpressions
open ExtendedLogic
inductive Expr where
  | atom (t : Truth)
  | phi
  | infinity (order : Nat)
  | neg (a : Expr)
  | power (a b : Expr)
  | ratio (a b : Expr)
  | meet (a b : Expr)
  deriving DecidableEq
def eval : Expr → Option Truth
  | .atom t => some t
  | .neg a => (eval a).map ExtendedLogic.neg
  | .meet a b => do
      let x ← eval a
      let y ← eval b
      pure (ExtendedLogic.meet x y)
  | _ => none
def trueFalse := Expr.power (.atom .truth) (.atom .falsehood)
def trueNegative := Expr.neg (.atom .truth)
def falseIndeterminate := Expr.power (.atom .falsehood) (.atom .indeterminate)
def truePhi := Expr.power (.atom .truth) .phi
def indeterminateTrue := Expr.ratio (.atom .indeterminate) (.atom .truth)
theorem negative_truth : eval trueNegative = some .falsehood := rfl
theorem power_preserved : eval trueFalse = none := rfl
theorem ratio_preserved : eval indeterminateTrue = none := rfl
end LogicExpressions
