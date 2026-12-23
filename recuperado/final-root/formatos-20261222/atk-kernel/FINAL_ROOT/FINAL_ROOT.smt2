; FINAL_ROOT.smt2 — gerado por FINAL_ROOT.py a partir de FINAL_ROOT.lean e da cadeia ATK.
; Esqueleto proposicional da cadeia: cada átomo é uma proposição Lean; cada asserção cita o
; teorema do kernel que a justifica. Não é uma prova: o kernel Lean é a autoridade.
; Resultados esperados estão em cada (check-sat); FINAL_ROOT.py check os reavalia por
; enumeração exaustiva (z3/cvc5 não estavam no ambiente de geração).
(set-logic QF_UF)
(set-option :produce-models true)

; átomos livres: 14 campos de ATK.ClosedMathReal.Lacunas, 4 metadados da V2, alvo e enunciados reais
(declare-const rh Bool)
(declare-const beal Bool)
(declare-const nsB3 Bool)
(declare-const nsO3 Bool)
(declare-const pnp Bool)
(declare-const modularidade Bool)
(declare-const mordellWeil Bool)
(declare-const bsdB6 Bool)
(declare-const bsdO6 Bool)
(declare-const bsdO7 Bool)
(declare-const hodgeB5 Bool)
(declare-const hodgeO5 Bool)
(declare-const ymB7 Bool)
(declare-const ymO8 Bool)
(declare-const meta_complete Bool)
(declare-const meta_faithful Bool)
(declare-const meta_provenance Bool)
(declare-const meta_empirical Bool)
(declare-const ALVO Bool)
(declare-const REAIS Bool)

; definições (equivalências provadas no kernel)
; ATK.ConcreteProofGraph.exact_fields_iff
(define-fun LACUNAS () Bool (and rh beal nsB3 nsO3 pnp modularidade mordellWeil bsdB6 bsdO6 bsdO7 hodgeB5 hodgeO5 ymB7 ymO8))
; ATK.FinalRootSpec.final_root_real_nonempty_iff
(define-fun FINAL_ROOT_REAL () Bool (and meta_complete meta_faithful meta_provenance meta_empirical LACUNAS))
; ATK.ClosedMathReal.lacuna_rh_iff
(define-fun RH_REAL () Bool rh)
; ATK.ClosedMathReal.lacuna_beal_iff
(define-fun BEAL_REAL () Bool beal)
; ATK.ClosedMathReal.lacuna_pnp_iff
(define-fun PNP_REAL () Bool pnp)

; implicações provadas no kernel
; ATK.ClosedMathReal.closedMath_real
(assert (=> LACUNAS ALVO))
; ATK.ClosedMathReal.ClosedMathRealAlvo (definição: EnunciadosReais ∧ …)
(assert (=> ALVO REAIS))
; ATK.ClosedMathReal.EnunciadosReais (definição)
(assert (=> REAIS (and RH_REAL BEAL_REAL PNP_REAL)))
; ATK.ConcreteProofGraph.modularityRule
(assert (=> bsdO7 modularidade))

; campos com termo no kernel
; FINAL_ROOT.campo_nsB3
(assert nsB3)
; FINAL_ROOT.campo_mordellWeil
(assert mordellWeil)

; consultas
; [nao_derivavel] Os termos do kernel não forçam o FINAL_ROOT real: há modelo com FINAL_ROOT_REAL falso.
; esperado: sat
(push 1)
(assert (not FINAL_ROOT_REAL))
(check-sat)
(pop 1)
; [consistente] O esqueleto não refuta o FINAL_ROOT real: há modelo com FINAL_ROOT_REAL verdadeiro.
; esperado: sat
(push 1)
(assert FINAL_ROOT_REAL)
(check-sat)
(pop 1)
; [residuo_suficiente] Metadados + 12 campos restantes forçam o FINAL_ROOT real (FINAL_ROOT.nonempty_iff_residuo).
; esperado: unsat
(push 1)
(assert (and (and meta_complete meta_faithful meta_provenance meta_empirical rh beal nsO3 pnp modularidade bsdB6 bsdO6 bsdO7 hodgeB5 hodgeO5 ymB7 ymO8) (not FINAL_ROOT_REAL)))
(check-sat)
(pop 1)
; [refutacao_esvazia] Refutar os enunciados reais esvazia o tipo (FINAL_ROOT.vazio_se_refutado).
; esperado: unsat
(push 1)
(assert (and (not REAIS) FINAL_ROOT_REAL))
(check-sat)
(pop 1)
; [rh_necessario] Habitar o FINAL_ROOT real exige RiemannHypothesis (lacuna_rh_iff).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not RH_REAL)))
(check-sat)
(pop 1)
; [necessario_rh] O campo rh é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not rh)))
(check-sat)
(pop 1)
; [necessario_beal] O campo beal é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not beal)))
(check-sat)
(pop 1)
; [necessario_nsO3] O campo nsO3 é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not nsO3)))
(check-sat)
(pop 1)
; [necessario_pnp] O campo pnp é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not pnp)))
(check-sat)
(pop 1)
; [necessario_modularidade] O campo modularidade é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not modularidade)))
(check-sat)
(pop 1)
; [necessario_bsdB6] O campo bsdB6 é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not bsdB6)))
(check-sat)
(pop 1)
; [necessario_bsdO6] O campo bsdO6 é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not bsdO6)))
(check-sat)
(pop 1)
; [necessario_bsdO7] O campo bsdO7 é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not bsdO7)))
(check-sat)
(pop 1)
; [necessario_hodgeB5] O campo hodgeB5 é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not hodgeB5)))
(check-sat)
(pop 1)
; [necessario_hodgeO5] O campo hodgeO5 é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not hodgeO5)))
(check-sat)
(pop 1)
; [necessario_ymB7] O campo ymB7 é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not ymB7)))
(check-sat)
(pop 1)
; [necessario_ymO8] O campo ymO8 é necessário (nonempty_iff_campos).
; esperado: unsat
(push 1)
(assert (and FINAL_ROOT_REAL (not ymO8)))
(check-sat)
(pop 1)
(exit)
