import Coexistence
import LogicExpressions
namespace ShantiCoexistence.InterfaceLogicExpressions
def evaluate (x : Carrier LogicExpressions.Expr) : Option ExtendedLogic.Truth × State := (LogicExpressions.eval x.1,x.2)
theorem state_preserved (x : Carrier LogicExpressions.Expr) : (evaluate x).2 = x.2 := rfl
theorem undefined_preserved (s : State) : (evaluate (LogicExpressions.trueFalse,s)).1 = none := rfl
end ShantiCoexistence.InterfaceLogicExpressions
