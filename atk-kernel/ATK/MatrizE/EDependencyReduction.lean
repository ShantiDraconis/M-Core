import ATK.MatrizE.EProofFusion
import ATK.BealProdutores931_20261231
import ATK.BealCanalBase23p20261231
/-! # Matriz E · redução de dependências

* `descarta_hipotese`: hipótese provada sai da cadeia.
* `beal_iff_seis`: em `beal_iff_sete` (#520) a hipótese Q1 é provada (`q1_fechada`); Beal ⇔ Q2 ∧ … ∧ Q7.
-/
namespace ATK.MatrizE
open ATK.Conditional.Beal ATK.BealProdutores931

theorem descarta_hipotese {A B C : Prop} (h : A → B → C) (ha : A) : B → C := h ha

theorem beal_iff_seis : BealConjecture ↔ Q F2 ∧ Q F3 ∧ Q F4 ∧ Q F5 ∧ Q F6 ∧ Q F7 :=
  beal_iff_sete.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨q1_fechada, h⟩⟩

#print axioms descarta_hipotese
#print axioms beal_iff_seis
end ATK.MatrizE
