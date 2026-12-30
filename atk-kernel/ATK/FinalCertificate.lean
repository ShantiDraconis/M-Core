import ATK.UnifiedObligations

/-!
# ATK — Arquivo terminal único: certificado final com prova e refutação preservadas

Este arquivo importa os dois ramos de cada linha (`ATK.UnifiedObligations`), registra quais
ramos o kernel já certificou, e define o certificado terminal como `FINAL_ROOT` com o lado
certificado de cada linha (`ATK.ConvergenceLedger.TerminalCertificate`).

Regras que o arquivo impõe:

1. **Lados literais.** O lado de cada linha tem de reduzir por `rfl`. Um lado escolhido por
   `Classical.em` não reduz (teste `lado_classico_rejeitado`) e daria `FINAL_ROOT` habitado
   para qualquer enunciado (`classical_spec_trivial`). A auditoria por `#print axioms` sozinha
   não separa esse caso, porque `Classical.choice` aparece em quase toda a Mathlib.
2. **Exclusividade.** Se uma linha tivesse os dois ramos fechados no kernel clássico, isso
   derivaria `False` (`inconsistencia_se_ambos`): é inconsistência, não fechamento.
3. **Preservação sem colapso (FDE).** Na camada de quatro valores os dois ramos são
   preservados juntos, e a teoria terminal não explode (`terminal_nao_trivial`). Esse
   fechamento vale **nessa lógica**; não resolve os enunciados clássicos.

Estado em 21/12/2026: nenhuma das sete linhas tem ramo certificado; o valor FDE de
"FINAL_ROOT habitado" é `(0,0)`.
-/

open ATK.ConvergenceLedger

namespace ATK.FinalCertificate

/-- As sete linhas, na ordem RH, Beal, NS, P vs NP, Hodge, BSD, YM. RH e Beal estão fixadas
nos enunciados oficiais; NS, P vs NP e BSD são passadas pelos enunciados de
`direct_terminal_gates.json`; Hodge e YM continuam sem modelo canônico (UNBOUND). -/
def alvos (ns pnp hodge bsd ym : Prop) : Fin 7 → Prop :=
  ![RiemannHypothesis, ATK.Conditional.Beal.BealConjectureQ, ns, pnp, hodge, bsd, ym]

/-- Ramos de prova certificados pelo kernel (literal). -/
def provaCertificada : ℕ → Bool := fun _ => false

/-- Ramos de refutação certificados pelo kernel (literal). -/
def refutacaoCertificada : ℕ → Bool := fun _ => false

/-- Valor FDE de cada linha a partir dos ramos certificados. -/
def valorLinha (i : Fin 7) : V4 := certValuation provaCertificada refutacaoCertificada i.val

/-- **Estado atual**: as sete linhas em `(0,0)`. -/
theorem estado_atual : ∀ i : Fin 7, valorLinha i = ⟨false, false⟩ := by decide

/-- Número de linhas com ramo certificado (0/7 em 21/12/2026). -/
def linhasCertificadas : ℕ :=
  ((List.finRange 7).filter fun i => provaCertificada i.val || refutacaoCertificada i.val).length

theorem linhas_certificadas_zero : linhasCertificadas = 0 := by decide

/-- Valor FDE da proposição "FINAL_ROOT habitado": `(1,0)` só quando as sete linhas têm
ramo certificado, `(0,1)` se alguma testemunha de inabitabilidade fosse certificada. -/
def valorFinalRoot : V4 := ⟨linhasCertificadas == 7, false⟩

theorem valor_final_root : valorFinalRoot = ⟨false, false⟩ := by decide

/-- **Exclusividade no arquivo terminal**: os dois ramos fechados ⇒ `False`. -/
theorem inconsistencia_se_ambos (ns pnp hodge bsd ym : Prop) (i : Fin 7)
    (hp : Closed (alvos ns pnp hodge bsd ym i) .prova)
    (hr : Closed (alvos ns pnp hodge bsd ym i) .refutacao) : False :=
  exclusividade _ hp hr

/-- **Não-trivialidade**: a teoria terminal FDE (com qualquer escolha de ramos, inclusive os
dois de uma linha) não acarreta um átomo novo. -/
theorem terminal_nao_trivial :
    ¬ Entails (terminalTheory 7 provaCertificada refutacaoCertificada) (.atom 7) :=
  terminal_nontrivial 7 provaCertificada refutacaoCertificada

/-- O certificado final: `FINAL_ROOT` com o lado de cada linha. Construí-lo exige os sete
fechamentos; hoje nenhum existe. -/
abbrev CertificadoFinal (ns pnp hodge bsd ym : Prop) : Type :=
  TerminalCertificate (alvos ns pnp hodge bsd ym)

/-- Correspondência: um certificado final produz `w : FINAL_ROOT` e `w₇ : ∏ᵢ (Pᵢ ⊔ ¬Pᵢ)`. -/
def testemunhas {ns pnp hodge bsd ym : Prop} (c : CertificadoFinal ns pnp hodge bsd ym) :
    FINAL_ROOT (sevenSpec (alvos ns pnp hodge bsd ym) c.side) × W7 (alvos ns pnp hodge bsd ym) :=
  (c.toFinalRoot, c.toW7)

/-- **Teste: lado clássico rejeitado.** `classicalSide P = .prova` não fecha por `rfl`. -/
theorem lado_classico_rejeitado (P : Prop) : True := by
  fail_if_success (have _h : classicalSide P = Side.prova := rfl)
  trivial

/-- **Teste: lado literal aceito.** -/
theorem lado_literal_aceito : (fun _ : Fin 7 => Side.prova) 0 = Side.prova := rfl

end ATK.FinalCertificate

#print axioms ATK.ConvergenceLedger.converging_never_closes
#print axioms ATK.ConvergenceLedger.no_explosion
#print axioms ATK.ConvergenceLedger.terminal_nontrivial
#print axioms ATK.ConvergenceLedger.final_root_nonempty_iff
#print axioms ATK.ConvergenceLedger.PiOneRoute.ind_tendsto
#print axioms ATK.UnifiedObligations.rh_unificada
#print axioms ATK.UnifiedObligations.nao_rh_unificada
#print axioms ATK.UnifiedObligations.O1_iff_limitada
#print axioms ATK.UnifiedObligations.O2_iff_caixas
#print axioms ATK.UnifiedObligations.ns_ponto_exato
#print axioms ATK.FinalCertificate.estado_atual
#print axioms ATK.FinalCertificate.terminal_nao_trivial
#print axioms ATK.FinalCertificate.inconsistencia_se_ambos
