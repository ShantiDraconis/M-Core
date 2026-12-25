import ATK.LogicaClassica
import Mathlib.Computability.Halting
/-!
Achado do motor de goals (24/12/2026): `ATK.LogicaClassica.Pi01` é verdadeiro para toda proposição,
porque `DecidablePred` é satisfeito pela decidibilidade clássica. Logo `RH_Pi01` e `beal_pi01`, como
estão definidos, não certificam a forma aritmética Π⁰₁. A forma que carrega conteúdo exige um predicado
computável (`ComputablePred`, Mathlib).
-/
namespace MotorGoals.Vacuidade

theorem pi01_vacuo (φ : Prop) : ATK.LogicaClassica.Pi01 φ :=
  ⟨fun _ => φ, Classical.decPred _, fun h _ => h, fun h => h 0⟩

theorem rh_pi01_vacuo : ATK.LogicaClassica.RH_Pi01 := pi01_vacuo _

/-- Π⁰₁ com conteúdo: `φ ↔ ∀ n, P n` com `P` computável. -/
def Pi01c (φ : Prop) : Prop := ∃ P : ℕ → Prop, ComputablePred P ∧ (φ ↔ ∀ n, P n)

/-- Folha corrigida de RH.c.pi01 (PROOF_REQUIRED; Davis–Matiyasevich–Robinson na literatura). -/
def RH_Pi01c : Prop := Pi01c RiemannHypothesis

end MotorGoals.Vacuidade

#print axioms MotorGoals.Vacuidade.pi01_vacuo
#print axioms MotorGoals.Vacuidade.rh_pi01_vacuo
