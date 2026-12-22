import ATK.Coexistence

/-!
# ATK — Coexistência como hipótese explícita e o estado `CLOSED_FDE` (21/12/2026)

Decisões do titular:

* a coexistência prova + refutação entra **no lugar de cada lacuna** como hipótese explícita
  (nunca `axiom`, nunca `sorry`): `coexistencia_final_root_math`;
* a regra "(1,1) nunca vira fechamento" foi retirada para a camada paraconsistente: existe agora o
  estado `CLOSED_FDE`, em que `FINAL_ROOT_MATH` fecha quando cada componente tem os dois ramos
  (valor (1,1)) e o kernel certifica a não explosão da teoria terminal.

Distinção (verificada aqui, não opinião): `CLOSED_FDE` vale para um enunciado **e** para a sua
negação (`closed_fde_nao_decide`), logo não é `CLOSED_MATH` e não muda `FINAL_ROOT` clássico,
que continua 0/7. O conteúdo de `CLOSED_FDE` está nas hipóteses residuais fixadas na
especificação e no teorema `final_root_math_residuos` (`¬(H⁺ ∧ H⁻)`).
-/

open ATK.ConvergenceLedger ATK.Coexistence

namespace ATK.FDEClosure

/-- Coexistência de prova e refutação do componente `i`, com as hipóteses fixadas em `S`. -/
abbrev Coexistencia {ι : Type} (S : MathSpec ι) (i : ι) : Type := UnifiedFor S i

/-- **Coexistência ⇒ FINAL_ROOT_MATH** (teorema condicional; a hipótese é explícita). -/
theorem coexistencia_final_root_math {ι : Type} (S : MathSpec ι) (h : ∀ i, Coexistencia S i) :
    Nonempty (FINAL_ROOT_MATH S) := ⟨h⟩

/-- Valor FDE de um componente com os dois ramos presentes. -/
def valorCoexistencia : V4 := ⟨true, true⟩

/-- `CLOSED_FDE(S)`: testemunha de `FINAL_ROOT_MATH S`, todos os `n` componentes em (1,1) e a
não trivialidade da teoria terminal certificada pelo kernel. -/
structure CLOSED_FDE {ι : Type} (S : MathSpec ι) (n : ℕ) where
  witness : FINAL_ROOT_MATH S
  naoTrivial : ¬ Entails (terminalTheory n (fun _ => true) (fun _ => true)) (.atom n)

/-- `CLOSED_FDE` nas duas linhas com desenvolvimentos no kernel (RH, Beal). -/
noncomputable def closedFDE_RH_Beal : CLOSED_FDE specSeteParcial 2 :=
  ⟨finalRootMathParcial, terminal_nontrivial 2 _ _⟩

/-- Especificação de um componente só, para um enunciado `P` dado. -/
def specUm (P : Prop) : MathSpec Unit := ⟨fun _ => P, fun _ => True, fun _ => P, fun _ => ¬ P⟩

/-- Componente unificado trivial para qualquer `P` (ramos `P → P` e `¬P → ¬P`). -/
def unificadoTrivial (P : Prop) : UnifiedFor (specUm P) () :=
  ⟨⟨⟨True, trivial⟩, ⟨True, P, fun h => h.2⟩, ⟨True, ¬ P, fun h => h.2⟩, ⟨rfl, rfl⟩⟩, rfl, rfl, rfl⟩

/-- `CLOSED_FDE` para qualquer `P`. -/
def closedFDE_qualquer (P : Prop) : CLOSED_FDE (specUm P) 1 :=
  ⟨fun _ => unificadoTrivial P, terminal_nontrivial 1 _ _⟩

/-- **Distinção**: `CLOSED_FDE` vale para `False` e para `True` (e para `P` e `¬P`); logo não decide
o enunciado clássico e não é `CLOSED_MATH`. -/
theorem closed_fde_nao_decide :
    Nonempty (CLOSED_FDE (specUm False) 1) ∧ Nonempty (CLOSED_FDE (specUm True) 1) :=
  ⟨⟨closedFDE_qualquer False⟩, ⟨closedFDE_qualquer True⟩⟩

end ATK.FDEClosure

#print axioms ATK.FDEClosure.coexistencia_final_root_math
#print axioms ATK.FDEClosure.closedFDE_RH_Beal
#print axioms ATK.FDEClosure.closed_fde_nao_decide
