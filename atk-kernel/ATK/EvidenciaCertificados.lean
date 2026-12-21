import ATK.ClosureLinks
import ATK.Veritas

/-!
# Evidência calculada dos certificados (camada FDE/Veritas sobre `Outcome`)

Liga os certificados clássicos de `ATK.ClosureLinks.Outcome` (prova **ou** refutação, verificados pelo kernel) aos
valores de Belnap de `ShantiDraconis.Veritas.Ev`, sem duplicar nenhuma das duas construções:
prova ↦ V (1,0), refutação ↦ F (0,1), nenhum certificado ↦ Nada (0,0); vários certificados se acumulam por ⊕.

Teorema central (`nunca_ambos`): no kernel clássico, certificados do **mesmo** enunciado nunca acumulam em Ambos.
Logo um (1,1) no registro nunca é "prova e refutação do mesmo enunciado sob as mesmas hipóteses": é diferença de
modelos (enunciado paramétrico), de formulações, ou de forças de evidência (kernel × literatura × numérico) — e
exige auditoria, nunca vira certificado terminal. A camada FDE organiza a evidência; não fecha o enunciado clássico.
-/

namespace ATK.EvidenciaCertificados

open ATK.ClosureLinks ShantiDraconis.Veritas ShantiDraconis.Veritas.Ev

/-- Valor de Belnap de um certificado: prova ↦ V, refutação ↦ F. -/
def ev {P : Prop} : Outcome P → Ev
  | .proved _ => V
  | .refuted _ => F

/-- Evidência acumulada (⊕) de uma lista de certificados do mesmo enunciado, a partir de Nada. -/
def evDe {P : Prop} (ws : List (Outcome P)) : Ev :=
  ws.foldl (fun x w => acumulo x (ev w)) Nada

theorem ev_proved {P : Prop} (p : P) : ev (Outcome.proved p) = V := rfl

theorem ev_refuted {P : Prop} (np : P → False) : ev (Outcome.refuted np) = F := rfl

/-- Sem certificado, a evidência é Nada (0,0): ausência de evidência, não falsidade. -/
theorem evDe_vazio {P : Prop} : evDe ([] : List (Outcome P)) = Nada := rfl

/-- Prova e refutação acumuladas formariam Ambos (1,1). -/
theorem acumulo_V_F : acumulo V F = Ambos := by decide

/-- **No kernel clássico, dois certificados do mesmo enunciado nunca acumulam em Ambos.** -/
theorem nunca_ambos {P : Prop} (w₁ w₂ : Outcome P) : acumulo (ev w₁) (ev w₂) ≠ Ambos := by
  cases w₁ with
  | proved p =>
    cases w₂ with
    | proved _ => exact (by decide : acumulo V V ≠ Ambos)
    | refuted np => exact absurd p np
  | refuted np =>
    cases w₂ with
    | proved p => exact absurd p np
    | refuted _ => exact (by decide : acumulo F F ≠ Ambos)

/-- Dois certificados do mesmo enunciado concordam: a evidência acumulada é a de qualquer um deles. -/
theorem acumulo_concorda {P : Prop} (w₁ w₂ : Outcome P) : acumulo (ev w₁) (ev w₂) = ev w₁ := by
  cases w₁ with
  | proved p =>
    cases w₂ with
    | proved _ => exact (by decide : acumulo V V = V)
    | refuted np => exact absurd p np
  | refuted np =>
    cases w₂ with
    | proved p => exact absurd p np
    | refuted _ => exact (by decide : acumulo F F = F)

/-- Um certificado tem `final` booleano definido: o fechamento clássico vem de V ou F, nunca de Ambos. -/
theorem final_de_certificado {P : Prop} (w : Outcome P) : final (ev w) = some (match w with
    | .proved _ => true | .refuted _ => false) := by
  cases w <;> rfl

end ATK.EvidenciaCertificados

#print axioms ATK.EvidenciaCertificados.nunca_ambos
#print axioms ATK.EvidenciaCertificados.acumulo_concorda
#print axioms ATK.EvidenciaCertificados.final_de_certificado
#print axioms ATK.EvidenciaCertificados.acumulo_V_F
