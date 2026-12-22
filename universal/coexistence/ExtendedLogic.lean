import ExpandedEquality
namespace ExtendedLogic
inductive Truth where
  | falsehood
  | indeterminate
  | truth
  deriving DecidableEq
def neg : Truth → Truth
  | .falsehood => .truth
  | .indeterminate => .indeterminate
  | .truth => .falsehood
def meet : Truth → Truth → Truth
  | .falsehood, _ => .falsehood
  | _, .falsehood => .falsehood
  | .truth, b => b
  | a, .truth => a
  | .indeterminate, .indeterminate => .indeterminate
def join (a b : Truth) : Truth := neg (meet (neg a) (neg b))
def implies (a b : Truth) : Truth := join (neg a) b
theorem double_neg (a : Truth) : neg (neg a) = a := by cases a <;> rfl
theorem indeterminate_fixed : neg .indeterminate = .indeterminate := rfl
theorem de_morgan (a b : Truth) : neg (meet a b) = join (neg a) (neg b) := by
  cases a <;> cases b <;> rfl
structure PrecisionContext where
  error : Nat
  tolerance : Nat
  order : Nat
def accepted (p : PrecisionContext) : Prop := p.error ≤ p.tolerance
theorem tolerance_monotone (p : PrecisionContext) (t : Nat)
    (h : accepted p) (k : p.tolerance ≤ t) : p.error ≤ t := Nat.le_trans h k
inductive ExtensionPoint where
  | finite (n : Int)
  | fundamental
  | infinity
  | infinitesimalOrder (n : Nat)
  | transfiniteOrder (label : Nat)
  deriving DecidableEq
structure Evidence where
  positive : Bool
  negative : Bool
def contradictory (e : Evidence) : Bool := e.positive && e.negative
end ExtendedLogic
