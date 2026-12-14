import Mathlib
namespace ATK.Closure.CrossAttack

theorem discharge {P Q : Prop} (source : P) (bridge : P → Q) : Q :=
  bridge source

theorem reverse_exclusion {P Q : Prop} (bridge : P → Q) (excluded : ¬ Q) : ¬ P :=
  fun hp => excluded (bridge hp)

theorem compose {P Q R : Prop} (f : P → Q) (g : Q → R) : P → R :=
  fun hp => g (f hp)

theorem mutual_transport {P Q : Prop} (f : P → Q) (g : Q → P) : P ↔ Q :=
  ⟨f, g⟩

theorem cycle_not_sufficient :
    ¬ (∀ P Q : Prop, (P → Q) → (Q → P) → P) := by
  intro h
  exact h False False (fun x => x) (fun x => x)

theorem joint_discharge {P Q R : Prop} (hp : P) (hq : Q)
    (bridge : P → Q → R) : R := bridge hp hq

end ATK.Closure.CrossAttack
#print axioms ATK.Closure.CrossAttack.discharge
#print axioms ATK.Closure.CrossAttack.reverse_exclusion
#print axioms ATK.Closure.CrossAttack.compose
#print axioms ATK.Closure.CrossAttack.mutual_transport
#print axioms ATK.Closure.CrossAttack.cycle_not_sufficient
#print axioms ATK.Closure.CrossAttack.joint_discharge
