import ATK.ComporIncond
import ATK.MordellWeilGeral
import ATK.BSDPortoes
import ATK.BSDRefinada
import ATK.LigacaoBSDTestes
import ATK.BSDContinuationBound
import ATK.DBNFechado
import ATK.DeBruijnNewman
import ATK.DInfinito
import ATK.FechamentoO1
import ATK.RHConvergence
import ATK.NecessidadeRH
import ATK.ZeroClasses.LittlewoodMu

/-!
# ATK — Elos condicionais tornados incondicionais por composição (classe 1)

Cada linha `compor_incond T com p` gera `ATK.Incondicionais.<T sem o prefixo ATK>`: o teorema `T`
com a hipótese fechada provada por `p` descarregada (o kernel confere ao adicionar).

Lista gerada da classificação `FINAL_ROOT/FINAL_ROOT.classes.json` (23/12/2026): só os elos com
hipótese de classe 1 cuja composição **ainda não existia** no ambiente. As que já existiam estão
registradas lá em `composicao.ja_existe_como` (ex.: `ATK.LigacaoBSDMW.posto_iff_mod`,
`ATK.LigacaoBSDMW.bsdFull_iff_mod`, `ATK.LigacaoBSDMW.taylor_iff_incondicional`,
`ATK.IntegracaoFCBSDMW.clayBSD_iff_weak`, `ATK.MapaLacunas.rh_iff_tn`).

Hipóteses descarregadas aqui, todas já provadas no kernel e listadas como faltantes pela auditoria
#293: Mordell–Weil (`ATK.MordellWeilGeral.mordellWeil`, `mordellWeilFraco`); a necessidade de
Báez-Duarte (`ATK.ZeroClasses.LittlewoodMu.necessidadeRH`); o critério de Báez-Duarte
(`ATK.NecessidadeRH.bdDistSq_iff_rh`); o fecho do conjunto de de Bruijn (`ATK.DBNF.isClosed_S`).
-/

compor_incond ATK.BSDPortoes.clay_fiel com ATK.MordellWeilGeral.mordellWeil
compor_incond ATK.BSDRefinada.bsdFull_iff_fraco com ATK.MordellWeilGeral.mordellWeilFraco
compor_incond ATK.LigacaoBSDTestes.taylor_of_clay com ATK.MordellWeilGeral.mordellWeil
compor_incond ATK.BSDContinuationBound.full_of_remaining com ATK.MordellWeilGeral.mordellWeil
compor_incond ATK.DInfinito.rh_iff_dInf_eq_zero com ATK.ZeroClasses.LittlewoodMu.necessidadeRH
compor_incond ATK.FechamentoO1.entradas_iff_rh com ATK.ZeroClasses.LittlewoodMu.necessidadeRH
compor_incond ATK.RHConvergence.rh_iff_limit_zero_of_criterion com ATK.NecessidadeRH.bdDistSq_iff_rh
compor_incond ATK.DBN.rh_iff_Lambda_eq_zero com ATK.DBNF.isClosed_S

#print axioms ATK.Incondicionais.BSDPortoes.clay_fiel
#print axioms ATK.Incondicionais.BSDRefinada.bsdFull_iff_fraco
#print axioms ATK.Incondicionais.LigacaoBSDTestes.taylor_of_clay
#print axioms ATK.Incondicionais.BSDContinuationBound.full_of_remaining
#print axioms ATK.Incondicionais.DInfinito.rh_iff_dInf_eq_zero
#print axioms ATK.Incondicionais.FechamentoO1.entradas_iff_rh
#print axioms ATK.Incondicionais.RHConvergence.rh_iff_limit_zero_of_criterion
#print axioms ATK.Incondicionais.DBN.rh_iff_Lambda_eq_zero
