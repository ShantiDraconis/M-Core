import ATK.FinalRootSolutionChain
import ATK.BealCaixasReflexao
import ATK.RHCD3Insuficiente

namespace Shanti.ConcreteEvidence
open Shanti.SolutionChain

def beal10Spec : Specification Unit where
  P := fun _ => ATK.UnifiedObligations.bealCaixa 10
  A := fun _ => True
  B := fun _ => False

def beal10Evidence : Evidence beal10Spec where
  positive := fun _ _ => ATK.BealCaixasReflexao.caixa10
  negative := fun _ h => False.elim h
  decideA := fun _ => isTrue trivial
  stableB := fun _ h => h (fun x => x)
  noGap := fun _ h => h.1 trivial

def beal10Witness : PSum (ATK.UnifiedObligations.bealCaixa 10)
    (¬ ATK.UnifiedObligations.bealCaixa 10) :=
  terminal beal10Evidence ()

#print axioms beal10Witness
#print axioms ATK.RHCD3Insuficiente.cd3_nao_suficiente
end Shanti.ConcreteEvidence
