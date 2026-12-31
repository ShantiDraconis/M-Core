import ATK.MatrizE.Convergence
/-! # Matriz E · construção de testemunhas

Uma testemunha terminal de um enunciado é um termo dele, só com axiomas padrão. Este módulo não constrói
nenhuma: 0/11.
-/
namespace ATK.MatrizE
/-- Testemunha = termo do próprio enunciado. -/
abbrev Testemunha (P : Prop) : Prop := P
theorem testemunha_eh_prova {P : Prop} (w : Testemunha P) : P := w
end ATK.MatrizE
