import Lean
import ATK.ArithmeticClosure
import ATK.BSDRefinada
import ATK.BaezDuarteBridge
import ATK.BDDistSqPort
import ATK.GramSchur
import ATK.BealCaixasReflexao
import ATK.BealCompleto
import ATK.BealDarmonMerel
import ATK.BealFermatDescent
import ATK.BealUniforme
import ATK.CertificadosZeta
import ATK.CircuitoExplicito
import ATK.ClosedMathReal
import ATK.ClosureLinks
import ATK.Coexistence
import ATK.CompressionFoundation
import ATK.Conditional.BSD
import ATK.Conditional.Beal
import ATK.Conditional.Hodge
import ATK.Conditional.NavierStokes
import ATK.Conditional.PvsNP
import ATK.Conditional.Riemann
import ATK.Conditional.RiemannLogDerivative
import ATK.Conditional.YangMills
import ATK.ConflictResolution
import ATK.ContracaoDN
import ATK.ConvergenceLedger
import ATK.CookLevinNP
import ATK.DiscreteLoss
import ATK.EdreiInteira
import ATK.ElosFortalecidos
import ATK.EnunciadosOficiais
import ATK.EsferaInversao
import ATK.FDEClosure
import ATK.FinalRoot
import ATK.FinalRootSpec
import ATK.ForaDaLinha
import ATK.HadamardGenero0
import ATK.HodgeAnalitico
import ATK.HodgeCartas
import ATK.HodgeOficial
import ATK.JanelasOrdemK
import ATK.L4Base
import ATK.LigacaoBSD
import ATK.LigacaoNS
import ATK.LigacaoPNP
import ATK.LogarithmicLoss
import ATK.LogicaClassica
import ATK.MapaLacunas
import ATK.MordellWeilGeral
import ATK.IntegracaoFCBSDMW
import ATK.LigacaoBSDMW
import ATK.PonteFreyMW
import ATK.KummerBernoulli
import ATK.Incondicionais
import ATK.ModeloPNP
import ATK.NSCriterio
import ATK.NSExplosao
import ATK.NecessidadeRH
import ATK.ObligationChains
import ATK.PemPpoly
import ATK.PonteNS
import ATK.QuebraNaoRH
import ATK.RHCD3Insuficiente
import ATK.RHEnergyAlgebra
import ATK.ResiduoMoebius
import ATK.ResiduoPontual
import ATK.ResiduoYM
import ATK.RiemannConcrete
import ATK.RotaNaoSuavizada
import ATK.SATemNP
import ATK.SetaDN
import ATK.Shannon
import ATK.SymmetricDissipation
import ATK.TerminalObligationAudit
import ATK.TerminalWitnesses
import ATK.TruncamentoCauda
import ATK.UnifiedObligations
import ATK.VarreduraHipoteses
import ATK.XiCrescimento
import ATK.XiTP
import ATK.YMOficial
import ATK.YMOsterwalderSchrader
import ATK.ZeroDeviation
import ATK.ZeroInfinito
import ATK.ZeroInfinityDuality
import ATK.ZerosTruncados
-- Módulos recuperados com pacote próprio em FINAL_ROOT/modulos/ (HerancaRH fica fora: importa a prova externa grh-lean)
import ATK.IndeterminacyStates
import ATK.RiemannConcrete
import ATK.BaezDuarteBridge
import ATK.NecessidadeRH
import ATK.DInfinito
import ATK.RelacionalDN
import ATK.BarreiraZero
import ATK.RiemannStates
import ATK.LogarithmicLoss
import ATK.DiscreteLoss
-- BEGIN IMPORTS SUBELOS (gerado de registro/SUBELOS_*.json por gerador/gen_final_root.py subelos)
import ATK.BealPartial
import ATK.GramSchur
import ATK.SetaDN
import ATK.SubelosBeal
import ATK.SubelosOutros
import ATK.SubelosRH
import ATK.UnifiedObligations
import ATK.ZetaRegiao
import ATK.ZetaRetangulo
-- END IMPORTS SUBELOS

/-!
# FINAL_ROOT — fonte canônica (autoridade demonstrativa)

Este arquivo é a **única fonte** do pacote `atk-kernel/FINAL_ROOT/`. Os demais formatos
(`FINAL_ROOT.json`, `.tex`, `.pdf`, `.dot`, `.md`, `.smt2`, `.py`, `.toml`, `.yaml`, `.axioms.json`,
`.certificate.json`, `.dependencies.json`, `.witnesses.json`, `.sha256`, `.provenance.json`) são
gerados por `FINAL_ROOT/gerador/gen_final_root.py` a partir da exportação deste arquivo
(`FINAL_ROOT_EXPORT=<caminho> lake env lean FINAL_ROOT/FINAL_ROOT.lean`). Nenhum formato auxiliar
substitui um habitante nem bloqueia uma prova.

Conteúdo:

1. **Definições terminais** (apelidos das definições já compiladas): `FINAL_ROOT.V2` (Σ I, VERIFIED_INDEX I,
   espelho de `MCore.GlobalVerification`), `FINAL_ROOT.CLASSICO` (∏ᵢ Pᵢ ⊕ ¬Pᵢ sobre os sete enunciados,
   YM na forma OS), `FINAL_ROOT.MATH` (∏ᵢ D⁺ᵢ ⊕ D⁻ᵢ) e `FINAL_ROOT.FDE` (`CLOSED_FDE`).
2. **Teoremas terminais** (apelidos de teoremas do kernel): exatidão do `FINAL_ROOT` (habitado ⟺
   metadados ∧ produtores), versão fiel (⟺ lacunas reais), nenhuma obrigação clássica fechada,
   `CLOSED_FDE` não decide, lema do elo, RH.2 descarregado.
3. **Registro de todas as cadeias** (`cadeias`): cada elo com nome Lean **verificado na elaboração**
   (literal ``` ``nome ``` falha se o nome não existir), papel, estado no vocabulário do registro
   (`ATK.ConvergenceLedger.ObState`, sem NULL) e suportes.
4. **Auditoria na elaboração** (`#final_root_audit`): para cada nome, coleta os axiomas
   transitivos (`Lean.collectAxioms`) e as constantes usadas; **falha o build** se
   * um elo em `VERIFIED`, `CLOSED_MATH`, `REFUTED` ou `CLOSED_FDE` não tiver teorema/definição
     com prova que o certifique;
   * qualquer teorema do registro depender de axioma fora de `propext`, `Classical.choice`,
     `Quot.sound` (inclui `sorryAx`);
   * o estado de um elo divergir de `ATK.ObligationChains.elosAbertos` ou de
     `MCore.Terminal.obrigacoes` (os registros do próprio kernel).

Estado clássico: **0/7** (`MCore.Terminal.nenhuma_fechada`). Nada aqui constrói um `wᵢ`.
-/

open Lean Elab Command Meta

namespace FINAL_ROOT

/-! ## 1. Definições terminais -/

/-- `FINAL_ROOT S := { I : UniversalIndex S // VERIFIED_INDEX I }` (espelho da V2 no `atk-kernel`). -/
abbrev V2 := ATK.FinalRootSpec.FINAL_ROOT

/-- Especificação Clay de `V2` (oito produtores). -/
abbrev SClay := ATK.FinalRootSpec.SClay

/-- Especificação fiel de `V2` (lacunas reais sobre os modelos genuínos). -/
abbrev SReal := ATK.FinalRootSpec.SReal

/-- Testemunha terminal clássica: `P ⊕ ¬P`. -/
abbrev Testemunha := MCore.Terminal.TerminalWitness

/-- `FINAL_ROOT_CLASSICAL` sobre os sete enunciados (RH, P vs NP, NS, YM na forma OS, BSD, Hodge, Beal). -/
abbrev CLASSICO := MCore.Terminal.FINAL_ROOT_SETE_OS

/-- `FINAL_ROOT_MATH(S) := ∏ᵢ (D⁺ᵢ ⊕ D⁻ᵢ)`. -/
abbrev MATH := @ATK.Coexistence.FINAL_ROOT_MATH

/-- `CLOSED_FDE`: testemunha de `FINAL_ROOT_MATH` com os componentes em (1,1). -/
abbrev FDE := @ATK.FDEClosure.CLOSED_FDE

/-! ## 2. Teoremas terminais (o kernel já os aceitou; aqui só recebem nome no pacote) -/

/-- Exatidão: `V2 (SClay M c f pr e)` é habitado ⟺ `c ∧ f ∧ pr ∧ e ∧ Produtores M`. -/
alias exato := ATK.FinalRootSpec.final_root_nonempty_iff
/-- Exatidão fiel: `V2 (SReal H Y c f pr e)` é habitado ⟺ metadados ∧ `LacunasQ H Y`. -/
alias exato_real := ATK.FinalRootSpec.final_root_real_nonempty_iff
/-- Todo habitante de `V2 (SClay …)` entrega os oito produtores. -/
alias produtores := ATK.FinalRootSpec.produtores_de_final_root
/-- Todo habitante da versão fiel entrega o alvo real. -/
alias alvo_real := ATK.FinalRootSpec.alvo_de_final_root_real
/-- Nenhuma das sete obrigações terminais está em `CLOSED_MATH` (estado clássico 0/7). -/
alias classico_zero := MCore.Terminal.nenhuma_fechada
/-- O tipo clássico sozinho é habitado classicamente: só os `wᵢ` explícitos certificam. -/
alias classico_trivial := MCore.Terminal.final_root_sete_classico
/-- `FINAL_ROOT_MATH` + decisão de cada resíduo ⇒ clássico. -/
alias math_para_classico := ATK.Coexistence.math_to_classical
/-- `CLOSED_FDE` vale para `False` e para `True`: não decide. -/
alias fde_nao_decide := ATK.FDEClosure.closed_fde_nao_decide
/-- `CONVERGING` nunca fecha sozinho. -/
alias convergente_nao_fecha := ATK.ConvergenceLedger.converging_never_closes
/-- Lema do elo: com `C` provado, nenhum elo de `C ∧ G → P` é estritamente mais fraco que `P`. -/
alias sem_elo_mais_fraco := ATK.MapaLacunas.sem_elo_estritamente_mais_fraco
/-- Elo residual de certificado provado ⟺ problema. -/
alias elo_residual := ATK.MapaLacunas.elo_residual_equivalente
/-- RH.2 (`RH_Edrei`) é teorema. -/
alias rh2 := ATK.MapaLacunas.rh_edrei
/-- `RH ↔ TN` sem hipótese. -/
alias rh_iff_tn := ATK.MapaLacunas.rh_iff_tn
/-- Conflito: `A → P` e `B → ¬P` excluem `A ∧ B`. -/
alias conflito := ATK.ConflictResolution.conflict_theorem

/-! ## 3. Registro das cadeias -/

/-- Estado: o vocabulário do kernel (`OPEN_MATH`, `PARAMETER_UNRESOLVED`, `WITNESS_REQUIRED`,
`PROOF_REQUIRED`, `VERIFICATION_REQUIRED`, `REFUTED`, `VERIFIED`, `CLOSED_MATH`, `CONVERGING`,
`CLOSED_FDE`). -/
abbrev Estado := ATK.ConvergenceLedger.ObState

open ATK.ConvergenceLedger.ObState

def Estado.str : Estado → String
  | OPEN_MATH => "OPEN_MATH" | PARAMETER_UNRESOLVED => "PARAMETER_UNRESOLVED"
  | WITNESS_REQUIRED => "WITNESS_REQUIRED" | PROOF_REQUIRED => "PROOF_REQUIRED"
  | VERIFICATION_REQUIRED => "VERIFICATION_REQUIRED" | REFUTED => "REFUTED"
  | VERIFIED => "VERIFIED" | CLOSED_MATH => "CLOSED_MATH" | CONVERGING => "CONVERGING"
  | CLOSED_FDE => "CLOSED_FDE" | VERIFIED_EXTERNAL => "VERIFIED_EXTERNAL"

/-- Estados que exigem certificado do kernel. -/
def Estado.exigeCertificado : Estado → Bool
  | VERIFIED | CLOSED_MATH | REFUTED | CLOSED_FDE => true
  | _ => false

/-- Papel do elo na cadeia. -/
inductive Papel where
  /-- Enunciado terminal `Pᵢ` (alvo de `wᵢ`). -/
  | terminal
  /-- Definição (tipo, modelo, especificação). -/
  | definicao
  /-- Elo aberto: `Prop` com o enunciado exato do que falta. -/
  | eloAberto
  /-- Elo que já foi descarregado no kernel. -/
  | descarga
  /-- Teorema de equivalência (`↔`). -/
  | equivalencia
  /-- Redução / implicação de cadeia (`G → P`). -/
  | reducao
  /-- Prova incondicional de um resultado parcial. -/
  | prova
  /-- Refutação de uma variante ou hipótese (o enunciado refutado fica `REFUTED`). -/
  | refutacao
  /-- Critério de refutação de `Pᵢ` (testemunha finita ⇒ `¬Pᵢ`). -/
  | criterioRefutacao
  /-- Habitante construído (termo de um tipo terminal ou parcial). -/
  | habitante
  deriving Repr, DecidableEq

def Papel.str : Papel → String
  | .terminal => "terminal" | .definicao => "definicao" | .eloAberto => "elo_aberto"
  | .descarga => "descarga" | .equivalencia => "equivalencia" | .reducao => "reducao"
  | .prova => "prova" | .refutacao => "refutacao" | .criterioRefutacao => "criterio_refutacao"
  | .habitante => "habitante"

/-- Um elo de cadeia. `nome` é verificado na elaboração (literal de nome resolvido). -/
structure Elo where
  id : String
  problema : String
  papel : Papel
  nome : Name
  estado : Estado
  /-- Declarações do kernel que certificam ou sustentam o estado. -/
  suporte : List Name := []
  /-- Ids de elos de que este depende na cadeia demonstrativa. -/
  depende : List String := []
  nota : String := ""
  /-- Avaliação do elo em relação ao enunciado do problema `Pᵢ`: `EQUIVALENTE` (G ↔ P provado),
  `MAIS_FORTE_OU_IGUAL` (G → P provado), `MAIS_FRACO_OU_IGUAL` (P → G provado), `NAO_SUFICIENTE`
  (G → P refutado ou insuficiente provado), `NAO_APLICAVEL` (definição, teorema já fechado), ou
  `NAO_AVALIADO`. -/
  relacao : String := "NAO_AVALIADO"
  /-- Teoremas do kernel que sustentam a avaliação (`#final_root_audit` exige que sejam provas). -/
  relacaoCert : List Name := []

/-- Instrumento numérico ou externo ao kernel: nunca fecha (`CONVERGING`, `VERIFICATION_REQUIRED`). -/
structure Instrumento where
  id : String
  problema : String
  caminho : String
  estado : Estado
  elo : String
  nota : String

/-- Subelo registrado sem declaração Lean própria (aberto, publicado não formalizado ou numérico). -/
structure SubeloSemNome where
  familia : String
  subelo : String
  estado : Estado
  nota : String

section registro
set_option linter.unusedVariables false

/-- **Todas as cadeias.** Ids `RH.1`…`BSD.1` coincidem com `ATK.ObligationChains.elosAbertos`;
ids `w_*` coincidem com `MCore.Terminal.obrigacoes`. -/
def cadeiasBase : List Elo := [
  -- GLOBAL: definições e teoremas terminais
  { id := "G.V2", problema := "GLOBAL", papel := .definicao, nome := ``ATK.FinalRootSpec.FINAL_ROOT,
    estado := VERIFIED, nota := "Σ I : UniversalIndex S, VERIFIED_INDEX I" },
  { id := "G.exato", problema := "GLOBAL", papel := .equivalencia,
    nome := ``ATK.FinalRootSpec.final_root_nonempty_iff, estado := VERIFIED, depende := ["G.V2"] },
  { id := "G.exato_real", problema := "GLOBAL", papel := .equivalencia,
    nome := ``ATK.FinalRootSpec.final_root_real_nonempty_iff, estado := VERIFIED, depende := ["G.V2"] },
  { id := "G.produtores", problema := "GLOBAL", papel := .reducao,
    nome := ``ATK.FinalRootSpec.produtores_de_final_root, estado := VERIFIED, depende := ["G.V2"] },
  { id := "G.raiz", problema := "GLOBAL", papel := .reducao,
    nome := ``ATK.FinalRoot.raiz_de_produtores, estado := VERIFIED, depende := ["G.produtores"] },
  { id := "G.CLASSICO", problema := "GLOBAL", papel := .terminal,
    nome := ``MCore.Terminal.FINAL_ROOT_SETE_OS, estado := PROOF_REQUIRED,
    suporte := [``MCore.Terminal.nenhuma_fechada, ``MCore.Terminal.seis_fieis],
    depende := ["w_RH", "w_PNP", "w_NS", "w_YM", "w_BSD", "w_Hodge", "w_Beal"],
    nota := "FINAL_ROOT_CLASSICAL: 0/7 wᵢ construídos" },
  { id := "G.classico_trivial", problema := "GLOBAL", papel := .prova,
    nome := ``MCore.Terminal.final_root_sete_classico, estado := VERIFIED, depende := ["G.CLASSICO"],
    nota := "o tipo sozinho não certifica nada" },
  { id := "G.MATH", problema := "GLOBAL", papel := .definicao,
    nome := ``ATK.Coexistence.FINAL_ROOT_MATH, estado := VERIFIED, nota := "∏ᵢ (D⁺ᵢ ⊕ D⁻ᵢ)" },
  { id := "G.math_para_classico", problema := "GLOBAL", papel := .reducao,
    nome := ``ATK.Coexistence.math_to_classical, estado := VERIFIED, depende := ["G.MATH", "G.CLASSICO"] },
  { id := "G.math_residuos", problema := "GLOBAL", papel := .prova,
    nome := ``ATK.Coexistence.final_root_math_residuos, estado := VERIFIED, depende := ["G.MATH"] },
  { id := "G.FDE", problema := "GLOBAL", papel := .definicao, nome := ``ATK.FDEClosure.CLOSED_FDE,
    estado := VERIFIED, depende := ["G.MATH"] },
  { id := "G.FDE_RH_Beal", problema := "GLOBAL", papel := .habitante,
    nome := ``ATK.FDEClosure.closedFDE_RH_Beal, estado := CLOSED_FDE, depende := ["G.FDE"],
    nota := "habitante de CLOSED_FDE nas linhas RH e Beal; não é CLOSED_MATH" },
  { id := "G.fde_nao_decide", problema := "GLOBAL", papel := .prova,
    nome := ``ATK.FDEClosure.closed_fde_nao_decide, estado := VERIFIED, depende := ["G.FDE"] },
  { id := "G.convergente_nao_fecha", problema := "GLOBAL", papel := .prova,
    nome := ``ATK.ConvergenceLedger.converging_never_closes, estado := VERIFIED },
  { id := "G.sem_elo_mais_fraco", problema := "GLOBAL", papel := .prova,
    nome := ``ATK.MapaLacunas.sem_elo_estritamente_mais_fraco, estado := VERIFIED },
  { id := "G.elo_residual", problema := "GLOBAL", papel := .equivalencia,
    nome := ``ATK.MapaLacunas.elo_residual_equivalente, estado := VERIFIED },
  { id := "G.conflito", problema := "GLOBAL", papel := .prova,
    nome := ``ATK.ConflictResolution.conflict_theorem, estado := VERIFIED },
  { id := "G.contexto_residual", problema := "GLOBAL", papel := .prova,
    nome := ``ATK.ConflictResolution.shared_context_residual, estado := VERIFIED },
  { id := "G.cauda", problema := "GLOBAL", papel := .prova,
    nome := ``ATK.TruncamentoCauda.estrita_nao_passa_ao_limite, estado := VERIFIED },
  { id := "G.testemunha_condicional", problema := "GLOBAL", papel := .reducao,
    nome := ``ATK.ObligationChains.testemunhaFinalRoot, estado := VERIFIED,
    depende := ["RH.1", "Beal.1"], nota := "TerminalCertificate a partir de RH_TN e Beal_Caixas (hipóteses)" },

  -- RH
  { id := "w_RH", problema := "RH", papel := .terminal, nome := ``ATK.EnunciadosOficiais.RH,
    estado := PROOF_REQUIRED, suporte := [``ATK.ForaDaLinha.riemann_iff_vazio],
    depende := ["RH.1", "RH.4", "RH.ULB"] },
  { id := "RH.1", problema := "RH", papel := .eloAberto, nome := ``ATK.ObligationChains.RH_TN,
    estado := PROOF_REQUIRED, suporte := [``ATK.MapaLacunas.rh_iff_tn, ``ATK.ObligationChains.rh_de_tn],
    nota := "positividade total da Toeplitz dos aₙ de Ξ",
    relacao := "EQUIVALENTE", relacaoCert := [``ATK.MapaLacunas.rh_iff_tn] },
  { id := "RH.2", problema := "RH", papel := .descarga, nome := ``ATK.ObligationChains.RH_Edrei,
    estado := CLOSED_MATH, suporte := [``ATK.MapaLacunas.rh_edrei, ``ATK.XiCresc.tn_de_rh],
    nota := "RH → TN; descarregado por XiCresc.tn_de_rh", relacao := "NAO_APLICAVEL" },
  { id := "RH.3", problema := "RH", papel := .eloAberto, nome := ``ATK.ObligationChains.RH_CD3,
    estado := PROOF_REQUIRED, suporte := [``ATK.MapaLacunas.rh_cd3_de_rh, ``ATK.ObligationChains.tn_cd3],
    depende := ["RH.1"], nota := "cD₃ ≥ 0 em toda janela; RH ⇒ RH.3",
    relacao := "MAIS_FRACO_OU_IGUAL", relacaoCert := [``ATK.MapaLacunas.rh_cd3_de_rh] },
  { id := "RH.3k", problema := "RH", papel := .eloAberto, nome := ``ATK.JanelasOrdemK.RH_CDk,
    estado := PROOF_REQUIRED, suporte := [``ATK.JanelasOrdemK.rh_cdk_de_tn, ``ATK.MapaLacunas.rh_cdk_de_rh],
    depende := ["RH.1"], relacao := "MAIS_FRACO_OU_IGUAL", relacaoCert := [``ATK.MapaLacunas.rh_cdk_de_rh] },
  { id := "RH.4", problema := "RH", papel := .eloAberto, nome := ``ATK.ObligationChains.RH_DInf,
    estado := PROOF_REQUIRED, suporte := [``ATK.MapaLacunas.dinf_iff_tn, ``ATK.ObligationChains.rh_de_dinf],
    nota := "D_∞ = 0", relacao := "EQUIVALENTE",
    relacaoCert := [``ATK.MapaLacunas.dinf_iff_tn, ``ATK.MapaLacunas.rh_iff_tn] },
  { id := "RH.ULB", problema := "RH", papel := .eloAberto, nome := ``ATK.Conditional.Riemann.UniformLogBound,
    estado := PROOF_REQUIRED, nota := "cota logarítmica uniforme (alvo Λ_N = ln N · W_N limitado)",
    relacao := "MAIS_FORTE_OU_IGUAL",
    relacaoCert := [``ATK.BDDistSqPort.rh_of_bd_bound, ``ATK.BDDistSqPort.concreteBD_iff_uniformLogBound] },
  { id := "RH.c.rh_iff_tn", problema := "RH", papel := .equivalencia, nome := ``ATK.MapaLacunas.rh_iff_tn,
    estado := VERIFIED, depende := ["RH.1", "RH.2"] },
  { id := "RH.c.rh_de_tn", problema := "RH", papel := .reducao, nome := ``ATK.ObligationChains.rh_de_tn,
    estado := VERIFIED, depende := ["RH.1"] },
  { id := "RH.c.tn_janela", problema := "RH", papel := .reducao, nome := ``ATK.ObligationChains.tn_janela,
    estado := VERIFIED, depende := ["RH.1"] },
  { id := "RH.c.tn_cd3", problema := "RH", papel := .reducao, nome := ``ATK.ObligationChains.tn_cd3,
    estado := VERIFIED, depende := ["RH.1", "RH.3"] },
  { id := "RH.c.rh_de_dinf", problema := "RH", papel := .reducao, nome := ``ATK.ObligationChains.rh_de_dinf,
    estado := VERIFIED, depende := ["RH.4"] },
  { id := "RH.c.dinf_iff_tn", problema := "RH", papel := .equivalencia, nome := ``ATK.MapaLacunas.dinf_iff_tn,
    estado := VERIFIED, depende := ["RH.4", "RH.1", "RH.2"] },
  { id := "RH.c.nao_rh_de_menor", problema := "RH", papel := .criterioRefutacao,
    nome := ``ATK.MapaLacunas.nao_rh_de_menor, estado := VERIFIED, depende := ["RH.2"] },
  { id := "RH.c.nao_rh_de_janela", problema := "RH", papel := .criterioRefutacao,
    nome := ``ATK.MapaLacunas.nao_rh_de_janela, estado := VERIFIED, depende := ["RH.2"] },
  { id := "RH.c.nao_rh_de_janelaK", problema := "RH", papel := .criterioRefutacao,
    nome := ``ATK.MapaLacunas.nao_rh_de_janelaK, estado := VERIFIED, depende := ["RH.2"] },
  { id := "RH.c.rh_iff_genero0", problema := "RH", papel := .equivalencia, nome := ``ATK.XiCresc.rh_iff_genero0,
    estado := VERIFIED },
  { id := "RH.c.rh_iff_menores", problema := "RH", papel := .equivalencia, nome := ``ATK.XiCresc.rh_iff_menores,
    estado := VERIFIED },
  { id := "RH.c.hadamard_tn", problema := "RH", papel := .prova, nome := ``ATK.Hadamard.hadamard_tn,
    estado := VERIFIED },
  { id := "RH.c.edrei_inteira", problema := "RH", papel := .prova, nome := ``ATK.Edrei.edrei_inteira,
    estado := VERIFIED },
  { id := "RH.c.vazio", problema := "RH", papel := .equivalencia, nome := ``ATK.ForaDaLinha.riemann_iff_vazio,
    estado := VERIFIED },
  { id := "RH.c.circulo", problema := "RH", papel := .equivalencia, nome := ``ATK.EsferaInversao.rh_iff_circulo,
    estado := VERIFIED, nota := "RH ↔ zeros no círculo de w = s/(1−s)" },
  { id := "RH.c.disco", problema := "RH", papel := .equivalencia, nome := ``ATK.EsferaInversao.naoRH_iff_disco,
    estado := VERIFIED },
  { id := "RH.c.truncados", problema := "RH", papel := .equivalencia, nome := ``ATK.ZerosTruncados.naoRH_iff,
    estado := VERIFIED },
  { id := "RH.c.DN", problema := "RH", papel := .equivalencia, nome := ``ATK.NecessidadeRH.rh_iff_DN,
    estado := VERIFIED, depende := ["RH.4"] },
  { id := "RH.c.iInf_DN", problema := "RH", papel := .equivalencia, nome := ``ATK.NecessidadeRH.rh_iff_iInf_DN,
    estado := VERIFIED },
  { id := "RH.c.DN_tendsto", problema := "RH", papel := .prova, nome := ``ATK.RiemannConcrete.DN_tendsto_iInf,
    estado := VERIFIED },
  { id := "RH.c.unificada", problema := "RH", papel := .equivalencia, nome := ``ATK.UnifiedObligations.rh_unificada,
    estado := VERIFIED },
  { id := "RH.c.O1_limitada", problema := "RH", papel := .equivalencia,
    nome := ``ATK.UnifiedObligations.O1_iff_limitada, estado := VERIFIED },
  { id := "RH.c.baez_duarte", problema := "RH", papel := .equivalencia,
    nome := ``ATK.BaezDuarteBridge.baezDuarteCriterion, estado := VERIFIED },
  { id := "RH.c.bd_descarregado", problema := "RH", papel := .descarga,
    nome := ``ATK.VarreduraHipoteses.bd_descarregado, estado := VERIFIED },
  { id := "RH.c.energia_o", problema := "RH", papel := .equivalencia, nome := ``ATK.SetaDN.rh_iff_energia_o,
    estado := VERIFIED, nota := "RH ⟺ E_N = o(N)" },
  { id := "RH.c.potencia_implica_rh", problema := "RH", papel := .reducao,
    nome := ``ATK.SetaDN.potencia_implica_rh, estado := VERIFIED },
  { id := "RH.c.soma_schur", problema := "RH", papel := .equivalencia, nome := ``ATK.GramSchur.rh_iff_soma_schur,
    estado := VERIFIED, depende := ["RH.4"], nota := "RH ⟺ Σ u_k²/s_k → D_1 (complemento de Schur da Gram)" },
  { id := "RH.c.log_diverge", problema := "RH", papel := .equivalencia, nome := ``ATK.GramSchur.rh_iff_log_diverge,
    estado := VERIFIED, nota := "RH ⟺ Σ log(D_n/D_{n+1}) → ∞" },
  { id := "RH.c.DN_telescopia", problema := "RH", papel := .prova, nome := ``ATK.GramSchur.DN_telescopia,
    estado := VERIFIED, nota := "D_N = D_1 − Σ u_k²/s_k" },
  { id := "RH.c.minorante_blocos", problema := "RH", papel := .reducao, nome := ``ATK.GramSchur.rh_de_minorante_blocos,
    estado := VERIFIED, nota := "perdas por bloco com Σ a_j = ∞ ⇒ RH (elo suficiente)" },
  { id := "RH.c.residuo_serie", problema := "RH", papel := .prova, nome := ``ATK.ResiduoPontual.residualSq_serie,
    estado := VERIFIED, nota := "integral → série no kernel" },
  { id := "RH.c.DN_le_serie", problema := "RH", papel := .prova, nome := ``ATK.ResiduoPontual.DN_le_serie,
    estado := VERIFIED },
  { id := "RH.c.bloco_cota", problema := "RH", papel := .prova, nome := ``ATK.RotaNaoSuavizada.bloco_cota,
    estado := VERIFIED },
  { id := "RH.c.cauda_abel", problema := "RH", papel := .prova, nome := ``ATK.ResiduoMoebius.cauda_abel,
    estado := VERIFIED },
  { id := "RH.c.residuo_log_deriv", problema := "RH", papel := .prova,
    nome := ``ATK.ZeroInfinito.residuo_log_deriv, estado := VERIFIED },
  { id := "RH.c.zero_vezes_infinito", problema := "RH", papel := .prova,
    nome := ``ATK.CertificadosZeta.zero_vezes_infinito, estado := VERIFIED, nota := "(s−1)ζ(s) → 1" },
  { id := "RH.c.quebra", problema := "RH", papel := .prova, nome := ``ATK.QuebraNaoRH.quebra, estado := VERIFIED },
  { id := "RH.c.pi01", problema := "RH", papel := .eloAberto, nome := ``ATK.LogicaClassica.RH_Pi01,
    estado := PROOF_REQUIRED, nota := "frente B: RH é Π⁰₁ no kernel (Davis–Matiyasevich–Robinson na literatura)",
    relacao := "NAO_APLICAVEL" },
  { id := "RH.c.dinf_incond", problema := "RH", papel := .equivalencia,
    nome := ``ATK.Incondicionais.DInfinito.rh_iff_dInf_eq_zero, estado := VERIFIED,
    relacao := "EQUIVALENTE", relacaoCert := [``ATK.Incondicionais.DInfinito.rh_iff_dInf_eq_zero],
    suporte := [``ATK.ZeroClasses.LittlewoodMu.necessidadeRH],
    nota := "RH ↔ d_∞ = 0 sem hipótese: a necessidade de Báez-Duarte já estava provada no kernel (classe 1), composição de 23/12" },
  { id := "RH.c.entradas_incond", problema := "RH", papel := .equivalencia,
    nome := ``ATK.Incondicionais.FechamentoO1.entradas_iff_rh, estado := VERIFIED,
    relacao := "EQUIVALENTE", relacaoCert := [``ATK.Incondicionais.FechamentoO1.entradas_iff_rh],
    suporte := [``ATK.ZeroClasses.LittlewoodMu.necessidadeRH], nota := "entradas da necessidade ↔ RH, sem hipótese" },
  { id := "RH.c.bd_incond", problema := "RH", papel := .equivalencia,
    nome := ``ATK.Incondicionais.RHConvergence.rh_iff_limit_zero_of_criterion, estado := VERIFIED,
    relacao := "EQUIVALENTE", relacaoCert := [``ATK.Incondicionais.RHConvergence.rh_iff_limit_zero_of_criterion],
    suporte := [``ATK.NecessidadeRH.bdDistSq_iff_rh], nota := "RH ↔ ínfimo de d_N² = 0, sem hipótese (critério de Báez-Duarte no kernel)" },
  { id := "RH.r.rh2_sem_genero", problema := "RH", papel := .refutacao,
    nome := ``ATK.ElosFortalecidos.rh2_sem_genero_refutado, estado := REFUTED },
  { id := "RH.r.rh4_finito", problema := "RH", papel := .refutacao,
    nome := ``ATK.ElosFortalecidos.rh4_finito_refutado, estado := REFUTED },
  { id := "RH.r.cd3_insuficiente", problema := "RH", papel := .refutacao,
    nome := ``ATK.RHCD3Insuficiente.cd3_nao_suficiente, estado := REFUTED, depende := ["RH.3"] },
  { id := "RH.r.logconcavidade", problema := "RH", papel := .refutacao,
    nome := ``ATK.XiTP.strict_logconcavity_not_sufficient_three, estado := REFUTED },
  { id := "RH.r.logDerivPositivity", problema := "RH", papel := .refutacao,
    nome := ``ATK.Conditional.RiemannLogDerivative.LogDerivPositivity, estado := REFUTED,
    suporte := [``ATK.VarreduraHipoteses.nao_logDerivPositivity] },
  { id := "RH.r.potencia", problema := "RH", papel := .refutacao, nome := ``ATK.SetaDN.DecaiPotencia,
    estado := REFUTED, suporte := [``ATK.SetaDN.potencia_refutada_fora, ``ATK.SetaDN.potencia_refutada_de_piso] },
  { id := "RH.r.uniforme", problema := "RH", papel := .refutacao, nome := ``ATK.SetaDN.uniforme_refutada,
    estado := REFUTED },
  { id := "RH.r.contracao", problema := "RH", papel := .refutacao, nome := ``ATK.FinalRoot.rota_contracao_morta,
    estado := REFUTED },

  -- P vs NP
  { id := "w_PNP", problema := "PNP", papel := .terminal, nome := ``ATK.EnunciadosOficiais.PNP,
    estado := PROOF_REQUIRED, suporte := [``ATK.EnunciadosOficiais.pnp_iff_modelo], depende := ["PNP.1"] },
  { id := "PNP.1", problema := "PNP", papel := .eloAberto, nome := ``ATK.Conditional.PvsNP.SATNotInP,
    estado := OPEN_MATH, suporte := [``ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P],
    nota := "SATNotInP modeloPNP SAT; equivalência com a ponte Cook–Levin do modelo",
    relacao := "EQUIVALENTE",
    relacaoCert := [``ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P, ``ATK.CookLevinNP.cookLevin] },
  { id := "PNP.c.sat_not_in_P", problema := "PNP", papel := .equivalencia,
    nome := ``ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P, estado := VERIFIED, depende := ["PNP.1"] },
  { id := "PNP.c.modelo", problema := "PNP", papel := .equivalencia, nome := ``ATK.EnunciadosOficiais.pnp_iff_modelo,
    estado := VERIFIED },
  { id := "PNP.c.cook_levin", problema := "PNP", papel := .prova, nome := ``ATK.CookLevinNP.cookLevin,
    estado := VERIFIED },
  { id := "PNP.c.sat_em_NP", problema := "PNP", papel := .prova, nome := ``ATK.SATemNP.sat_em_NP_modelo,
    estado := VERIFIED },
  { id := "PNP.c.P_sub_NP", problema := "PNP", papel := .prova, nome := ``ATK.ModeloPNP.P_sub_NP,
    estado := VERIFIED },
  { id := "PNP.c.ppoly", problema := "PNP", papel := .reducao, nome := ``ATK.PemPpoly.p_ne_np_de_naoPpoly,
    estado := VERIFIED },
  { id := "PNP.c.shannon", problema := "PNP", papel := .prova, nome := ``ATK.Shannon.shannon, estado := VERIFIED },
  { id := "PNP.c.depende_modelo", problema := "PNP", papel := .prova,
    nome := ``ATK.FinalRoot.pnp_depende_do_modelo, estado := VERIFIED },

  -- Navier–Stokes
  { id := "w_NS", problema := "NS", papel := .terminal, nome := ``ATK.EnunciadosOficiais.NS,
    estado := PROOF_REQUIRED, suporte := [``ATK.EnunciadosOficiais.ns_iff_clay], depende := ["NS.1", "NS.2"] },
  { id := "NS.1", problema := "NS", papel := .eloAberto, nome := ``ATK.ObligationChains.NS_Desigualdade,
    estado := PROOF_REQUIRED, nota := "desigualdade diferencial da enstrofia; com dado pequeno fecha (ns_dado_pequeno), dados grandes explodem a comparação (ns_regime_acima)",
    relacao := "NAO_SUFICIENTE",
    relacaoCert := [``ATK.ObligationChains.ns_dado_pequeno, ``ATK.UnifiedObligations.ns_regime_acima] },
  { id := "NS.2", problema := "NS", papel := .eloAberto,
    nome := ``ATK.Conditional.NavierStokes.EnstrophyAPrioriBoundQ, estado := OPEN_MATH,
    nota := "dados grandes (O3): enunciado Lean mais próximo do rótulo NS.2 de elosAbertos" },
  { id := "NS.c.clay", problema := "NS", papel := .equivalencia, nome := ``ATK.EnunciadosOficiais.ns_iff_clay,
    estado := VERIFIED },
  { id := "NS.c.clayA", problema := "NS", papel := .equivalencia, nome := ``ATK.LigacaoNS.clayA_iff,
    estado := VERIFIED },
  { id := "NS.c.criterio", problema := "NS", papel := .prova, nome := ``ATK.NSCriterio.criterio, estado := VERIFIED },
  { id := "NS.c.dado_pequeno", problema := "NS", papel := .prova, nome := ``ATK.ObligationChains.ns_dado_pequeno,
    estado := VERIFIED },
  { id := "NS.c.regime_abaixo", problema := "NS", papel := .prova, nome := ``ATK.UnifiedObligations.ns_regime_abaixo,
    estado := VERIFIED },
  { id := "NS.c.ponto_exato", problema := "NS", papel := .prova, nome := ``ATK.UnifiedObligations.ns_ponto_exato,
    estado := VERIFIED },
  { id := "NS.c.regime_acima", problema := "NS", papel := .prova, nome := ``ATK.UnifiedObligations.ns_regime_acima,
    estado := VERIFIED },
  { id := "NS.c.taxa_leray", problema := "NS", papel := .prova, nome := ``ATK.NSExplosao.taxa_leray,
    estado := VERIFIED },
  { id := "NS.c.depende_modelo", problema := "NS", papel := .prova, nome := ``ATK.FinalRoot.ns_depende_do_modelo,
    estado := VERIFIED },

  -- Yang–Mills
  { id := "w_YM", problema := "YM", papel := .terminal, nome := ``ATK.YMOS.YM_OS, estado := PROOF_REQUIRED,
    depende := ["YM.OS0", "YM.OS1", "YM.OS2", "YM.OS3", "YM.NG", "YM.gap", "YM.ponte"],
    nota := "YM na forma Osterwalder–Schrader (decisão do titular, 22/12/2026)" },
  { id := "YM.0", problema := "YM", papel := .definicao, nome := ``ATK.Conditional.YangMills.YMModel,
    estado := PARAMETER_UNRESOLVED, nota := "modelo L5" },
  { id := "YM.OS0", problema := "YM", papel := .eloAberto, nome := ``ATK.YMOS.LimiteContinuo, estado := PROOF_REQUIRED },
  { id := "YM.OS1", problema := "YM", papel := .eloAberto, nome := ``ATK.YMOS.OS1, estado := PROOF_REQUIRED,
    suporte := [``ATK.YMOS.nula_OS1] },
  { id := "YM.OS2", problema := "YM", papel := .eloAberto, nome := ``ATK.YMOS.OS2, estado := PROOF_REQUIRED,
    suporte := [``ATK.YMOS.nula_OS2] },
  { id := "YM.OS3", problema := "YM", papel := .eloAberto, nome := ``ATK.YMOS.OS3, estado := PROOF_REQUIRED,
    suporte := [``ATK.YMOS.nula_OS3] },
  { id := "YM.NG", problema := "YM", papel := .eloAberto, nome := ``ATK.YMOS.NaoGaussiana, estado := PROOF_REQUIRED,
    suporte := [``ATK.YMOS.nula_gaussiana] },
  { id := "YM.gap", problema := "YM", papel := .eloAberto, nome := ``ATK.YMOS.GapEuclidiano, estado := PROOF_REQUIRED,
    suporte := [``ATK.YMOS.nula_gap] },
  { id := "YM.ponte", problema := "YM", papel := .eloAberto, nome := ``ATK.ResiduoYM.OSConverse,
    estado := PROOF_REQUIRED, nota := "ponte OS → Wightman (YMNucleo)" },
  { id := "YM.c.clay_nucleo", problema := "YM", papel := .reducao, nome := ``ATK.YMOficial.clay_implica_nucleo,
    estado := VERIFIED },
  { id := "YM.c.trivial", problema := "YM", papel := .prova, nome := ``ATK.YMOficial.trivial_nao_e_nao_trivial,
    estado := VERIFIED },

  -- BSD
  { id := "w_BSD", problema := "BSD", papel := .terminal, nome := ``ATK.EnunciadosOficiais.BSD,
    estado := PROOF_REQUIRED, depende := ["BSD.1"] },
  { id := "BSD.1", problema := "BSD", papel := .eloAberto, nome := ``ATK.Conditional.BSD.RankOpenQ,
    estado := OPEN_MATH, suporte := [``ATK.Conditional.BSD.RefinedOpen, ``ATK.BSDRefinada.refinedOpen_iff],
    nota := "RankOpenQ / RefinedOpen" },
  { id := "BSD.c.posto", problema := "BSD", papel := .equivalencia, nome := ``ATK.LigacaoBSD.posto_iff,
    estado := VERIFIED },
  { id := "BSD.c.zero_posto", problema := "BSD", papel := .equivalencia, nome := ``ATK.LigacaoBSD.zero_iff_posto_pos,
    estado := VERIFIED },
  { id := "BSD.c.full", problema := "BSD", papel := .equivalencia, nome := ``ATK.BSDRefinada.bsdFull_iff,
    estado := VERIFIED },
  { id := "BSD.c.E32", problema := "BSD", papel := .equivalencia, nome := ``ATK.BSDRefinada.formula_E32_iff,
    estado := VERIFIED },
  { id := "BSD.c.tamagawa", problema := "BSD", papel := .prova, nome := ``ATK.BSDRefinada.tamagawa_eq_prod,
    estado := VERIFIED },
  { id := "BSD.c.mordell_weil", problema := "BSD", papel := .descarga, nome := ``ATK.MordellWeilGeral.mordellWeil,
    estado := CLOSED_MATH, suporte := [``ATK.MordellWeilGeral.mordellWeilFraco, ``ATK.MordellWeilGeral.mordellWeil_fg],
    nota := "Mordell–Weil para toda curva elíptica sobre ℚ, no kernel: descarrega a hipótese MordellWeil (antes listada como faltante)" },
  { id := "BSD.c.mordell_weil_q", problema := "BSD", papel := .descarga, nome := ``ATK.IntegracaoFCBSDMW.mordellWeilQ,
    estado := CLOSED_MATH, nota := "MordellWeilQ (formal-conjectures) a partir de MordellWeilGeral.mordellWeilFraco" },
  { id := "BSD.c.hasse_weil_mod", problema := "BSD", papel := .reducao,
    nome := ``ATK.IntegracaoFCBSDMW.hasseWeilQ_de_modularidade, estado := VERIFIED,
    nota := "HasseWeilQ reduzida à Modularidade (classe 2, PROOF_REQUIRED)" },

  -- Hodge
  { id := "w_Hodge", problema := "Hodge", papel := .terminal, nome := ``ATK.EnunciadosOficiais.Hodge,
    estado := WITNESS_REQUIRED, depende := ["Hodge.0", "Hodge.C"],
    nota := "depende de construções que a Mathlib não tem" },
  { id := "Hodge.0", problema := "Hodge", papel := .definicao, nome := ``ATK.Conditional.Hodge.HodgeModel,
    estado := PARAMETER_UNRESOLVED, nota := "modelo L3" },
  { id := "Hodge.C", problema := "Hodge", papel := .definicao, nome := ``ATK.HodgeOficial.ConstrucoesHodge,
    estado := WITNESS_REQUIRED, suporte := [``ATK.HodgeOficial.hodge_cl_zero_iff],
    nota := "ponte esquema ↔ ideal, X(ℂ) subvariedade, de Rham, classe de ciclo" },
  { id := "Hodge.c.XC_compacto", problema := "Hodge", papel := .prova, nome := ``ATK.HodgeAnalitico.compactSpace_XC,
    estado := VERIFIED },
  { id := "Hodge.c.PN_hausdorff", problema := "Hodge", papel := .prova, nome := ``ATK.HodgeAnalitico.t2Space_PN,
    estado := VERIFIED },
  { id := "Hodge.c.PN_variedade", problema := "Hodge", papel := .prova, nome := ``ATK.HodgeCartas.isManifold_PN,
    estado := VERIFIED },
  { id := "Hodge.c.cl_zero", problema := "Hodge", papel := .equivalencia, nome := ``ATK.HodgeOficial.hodge_cl_zero_iff,
    estado := VERIFIED, nota := "construções degeneradas mudam o enunciado" },

  -- Beal
  { id := "w_Beal", problema := "Beal", papel := .terminal, nome := ``ATK.EnunciadosOficiais.Beal,
    estado := PROOF_REQUIRED, depende := ["Beal.1"] },
  { id := "Beal.1", problema := "Beal", papel := .eloAberto, nome := ``ATK.ObligationChains.Beal_Caixas,
    estado := PROOF_REQUIRED, suporte := [``ATK.UnifiedObligations.beal_iff_caixas],
    nota := "todas as caixas", relacao := "EQUIVALENTE",
    relacaoCert := [``ATK.UnifiedObligations.beal_iff_caixas] },
  { id := "Beal.c.caixas", problema := "Beal", papel := .equivalencia, nome := ``ATK.UnifiedObligations.beal_iff_caixas,
    estado := VERIFIED, depende := ["Beal.1"] },
  { id := "Beal.c.de_caixas", problema := "Beal", papel := .reducao, nome := ``ATK.ObligationChains.beal_de_caixas,
    estado := VERIFIED, depende := ["Beal.1"] },
  { id := "Beal.c.caixa4", problema := "Beal", papel := .habitante, nome := ``ATK.ObligationChains.caixa4,
    estado := VERIFIED },
  { id := "Beal.c.caixa10", problema := "Beal", papel := .habitante, nome := ``ATK.BealCaixasReflexao.caixa10,
    estado := VERIFIED },
  { id := "Beal.c.familia", problema := "Beal", papel := .prova, nome := ``ATK.BealUniforme.beal_familia,
    estado := VERIFIED, nota := "lei uniforme: 3 ∣ mdc ou 4 ∣ mdc dos expoentes" },
  { id := "Beal.c.flt", problema := "Beal", papel := .prova, nome := ``ATK.BealUniforme.sem_solucao_de_flt,
    estado := VERIFIED },
  { id := "Beal.c.descida", problema := "Beal", papel := .equivalencia,
    nome := ``ATK.BealFermatDescent.beal_iff_residual_descida, estado := VERIFIED },
  { id := "Beal.c.residual", problema := "Beal", papel := .reducao, nome := ``ATK.BealCompleto.residual_de_beal,
    estado := VERIFIED },
  { id := "Beal.c.pi01", problema := "Beal", papel := .prova, nome := ``ATK.LogicaClassica.beal_pi01,
    estado := VERIFIED, nota := "frente B: Beal é Π⁰₁" },
  { id := "Beal.c.falso_certificado", problema := "Beal", papel := .criterioRefutacao,
    nome := ``ATK.LogicaClassica.beal_falso_certificado, estado := VERIFIED },
  { id := "Beal.ext.FLT", problema := "Beal", papel := .eloAberto, nome := ``FermatLastTheorem,
    estado := VERIFIED_EXTERNAL,
    nota := "certificado externo (decisão do titular, 23/12/2026): Anthropic, anthropics/fermats-last-theorem 6e837e7, Lean 4.33.1, Mathlib v4.33.0, verificação de 04/09/2026 com os três axiomas padrão; não compilado neste repositório (atk-fermat: 0 execuções; registro/EXECUCOES_EXTERNAS_20261223.json). Os elos condicionais a FermatLastTheorem fecham dado este certificado, não no kernel. No kernel: FLT(n) para 3 ≤ n ≤ 22 e todo primo regular (ATK.FermatRegular)" },
  { id := "Beal.c.frey_mw", problema := "Beal", papel := .prova, nome := ``ATK.PonteFreyMW.equacao_frey_mw,
    estado := VERIFIED, suporte := [``ATK.PonteFreyMW.equacao_frey_beal_mw, ``ATK.FreyBeal.frey_Δ, ``ATK.MordellWeilGeral.mordellWeil_fg],
    nota := "equação única Frey–Mordell–Weil: solução de FLT(n) (ou de Beal) ⇒ E/ℚ elíptica, Δ explícito, E(ℚ) finitamente gerado, torção 2 completa" },
  { id := "Beal.c.kummer_lado", problema := "Beal", papel := .prova, nome := ``ATK.KummerBernoulli.ladoBernoulli_31,
    estado := VERIFIED, suporte := [``ATK.KummerBernoulli.ladoBernoulli_23, ``ATK.KummerBernoulli.ladoBernoulli_29],
    nota := "p ∤ num(B_k), k par ≤ p − 3, para p = 23, 29, 31 (Bernoulli no kernel)" },
  { id := "Beal.c.irregular_37", problema := "Beal", papel := .prova, nome := ``ATK.KummerBernoulli.irregular_37,
    estado := VERIFIED, nota := "37 ∣ num(B₃₂): 37 irregular, rota regular não serve" },
  { id := "Beal.c.kummer", problema := "Beal", papel := .reducao, nome := ``ATK.KummerBernoulli.bealFor_mdc_kummer,
    estado := VERIFIED, depende := ["Beal.c.kummer_lado"],
    nota := "BealFor com p ∣ mdc, p ∈ {23, 29, 31}, dado o critério de Kummer (CriterioKummer: classe 2, PROOF_REQUIRED)" }
]

/-- Instrumentos fora do kernel (não fecham nada; estados `CONVERGING` / `VERIFICATION_REQUIRED`). -/
def instrumentos : List Instrumento := [
  ⟨"I.suavizado", "RH", "numerics/nyman_beurling_suave_cert.py", CONVERGING, "RH.ULB",
    "rota suavizada μ(k)(1−ln k/ln N): ‖r‖² certificado até N = 10⁴ (0,0469 ± 0,0002), ainda caindo"⟩,
  ⟨"I.lambdaN", "RH", "numerics/lambda_N_moebius_corrigido_cert.json", VERIFICATION_REQUIRED, "RH.ULB",
    "Λ_N certificado até N = 3000 para μ truncado corrigido; W_N estável ≈ 0,033–0,038"⟩,
  ⟨"I.arb_zeta", "RH", "registro/certificados_arb/zeta_ABC_20261222.json", VERIFICATION_REQUIRED, "RH.c.zero_vezes_infinito",
    "primeiro zero e zero de P₅₀ por Arb; lacuna de kernel registrada"⟩,
  ⟨"I.xi_janelas", "RH", "atk-kernel/numerics/xi_janelas_ordem4_6.json", VERIFICATION_REQUIRED, "RH.3k",
    "janelas de ordem 4–6 dos aₙ de Ξ (numérico)"⟩,
  ⟨"I.gram_schur", "RH", "numerics/gram_schur_arb.json", VERIFICATION_REQUIRED, "RH.c.minorante_blocos",
    "D_N por Gram de Vasyunin em bolas Arb (384 bits) até N = 64; D_64·ln 65 ≈ 0,0475; fórmula de Vasyunin fora do kernel"⟩,
  ⟨"I.smtlib", "GLOBAL", "formatos/smtlib", VERIFICATION_REQUIRED, "RH.3",
    "39 restrições SMT-LIB (janelas finitas, contraexemplos); instrumento"⟩
]

-- BEGIN SUBELOS (gerado de registro/SUBELOS_*.json por gerador/gen_final_root.py subelos)
-- fonte: registro/SUBELOS_20261222.json (sha256 ea0adfcf252f252ce21acfe7dae62b20a5746dad110bb6cd4b70993401de11db)
def cadeiasSubelos : List Elo := [
  { id := "w_RH.F1", problema := "RH", papel := .equivalencia, nome := ``ATK.SubelosRH.rh_iff_Z, estado := VERIFIED,
    suporte := [``ATK.SubelosRH.Z_mono], relacao := "EQUIVALENTE", relacaoCert := [``ATK.SubelosRH.rh_iff_Z],
    nota := "família Z σ₀ (semiplano Re s ≥ σ₀ sem zeros) de w_RH (SUBELOS_20261222.json)" },
  { id := "w_RH.F1.1", problema := "RH", papel := .prova, nome := ``ATK.SubelosRH.Z_um, estado := CLOSED_MATH,
    suporte := [], depende := ["w_RH.F1"], nota := "Z 1" },
  { id := "w_RH.F2", problema := "RH", papel := .equivalencia, nome := ``ATK.SubelosRH.rh_iff_largura, estado := VERIFIED,
    suporte := [``ATK.SubelosRH.largura_mono], relacao := "EQUIVALENTE", relacaoCert := [``ATK.SubelosRH.rh_iff_largura],
    nota := "família Largura f (todo zero com Re s < 1 − f(Im s)) de w_RH (SUBELOS_20261222.json)" },
  { id := "w_RH.F2.1", problema := "RH", papel := .prova, nome := ``ATK.SubelosRH.largura_c, estado := CLOSED_MATH,
    suporte := [``ATK.ZetaRegiao.faixa_estreitada], depende := ["w_RH.F2"], nota := "f(t) = 1/(256·(9+4|t|)⁴·(3+3|t|))" },
  { id := "w_RH.F3", problema := "RH", papel := .equivalencia, nome := ``ATK.SubelosRH.rh_iff_RHAte, estado := VERIFIED,
    suporte := [``ATK.ZetaRetangulo.riemann_iff_ate, ``ATK.SubelosRH.RHAte_mono], relacao := "EQUIVALENTE", relacaoCert := [``ATK.SubelosRH.rh_iff_RHAte],
    nota := "família RHAte T (zeros com |Im s| ≤ T na linha) de w_RH (SUBELOS_20261222.json)" },
  { id := "w_RH.F3.1", problema := "RH", papel := .prova, nome := ``ATK.ZetaRetangulo.riemannAte_raiz, estado := CLOSED_MATH,
    suporte := [], depende := ["w_RH.F3"], nota := "T < √3/2" },
  { id := "w_RH.F4", problema := "RH", papel := .equivalencia, nome := ``ATK.SubelosRH.rh_iff_E, estado := VERIFIED,
    suporte := [``ATK.SubelosRH.E_mono], relacao := "EQUIVALENTE", relacaoCert := [``ATK.SubelosRH.rh_iff_E],
    nota := "família E ε (∃ N, D_N < ε) de w_RH (SUBELOS_20261222.json)" },
  { id := "w_RH.F4.1", problema := "RH", papel := .prova, nome := ``ATK.SubelosRH.E_maior_que_um, estado := CLOSED_MATH,
    suporte := [], depende := ["w_RH.F4"], nota := "ε > 1" },
  { id := "w_RH.F5", problema := "RH", papel := .reducao, nome := ``ATK.SubelosRH.rh_de_suaveLog, estado := VERIFIED,
    suporte := [], relacao := "MAIS_FORTE_OU_IGUAL", relacaoCert := [``ATK.SubelosRH.rh_de_suaveLog],
    nota := "família SuaveLog C (‖r_N‖² ≤ C/ln N, coeficientes μ(k)(1 − ln k/ln N)) de w_RH (SUBELOS_20261222.json)" },
  { id := "w_RH.F6", problema := "RH", papel := .equivalencia, nome := ``ATK.GramSchur.rh_iff_soma_schur, estado := VERIFIED,
    suporte := [], relacao := "EQUIVALENTE", relacaoCert := [``ATK.GramSchur.rh_iff_soma_schur],
    nota := "família Schur Σ u_k²/s_k (Gram de Báez-Duarte) de w_RH (SUBELOS_20261222.json)" },
  { id := "w_RH.F6.1", problema := "RH", papel := .prova, nome := ``ATK.GramSchur.DN_succ, estado := CLOSED_MATH,
    suporte := [], depende := ["w_RH.F6"], nota := "passo exato, telescopia, perda relativa = u²/(s·D_N)" },
  { id := "w_RH.F7", problema := "RH", papel := .reducao, nome := ``ATK.GramSchur.rh_de_minorante_blocos, estado := VERIFIED,
    suporte := [], relacao := "MAIS_FORTE_OU_IGUAL", relacaoCert := [``ATK.GramSchur.rh_de_minorante_blocos],
    nota := "família Minorante de perda relativa por blocos de w_RH (SUBELOS_20261222.json)" },
  { id := "w_RH.F8", problema := "RH", papel := .equivalencia, nome := ``ATK.GramSchur.rh_iff_log_diverge, estado := VERIFIED,
    suporte := [], relacao := "EQUIVALENTE", relacaoCert := [``ATK.GramSchur.rh_iff_log_diverge],
    nota := "família Ordem logarítmica discreta Λ_n de w_RH (SUBELOS_20261222.json)" },
  { id := "w_RH.F8.1", problema := "RH", papel := .prova, nome := ``ATK.GramSchur.log_telescopia, estado := CLOSED_MATH,
    suporte := [], depende := ["w_RH.F8"], nota := "telescopia logarítmica" },
  { id := "w_RH.F8.2", problema := "RH", papel := .prova, nome := ``ATK.SetaDN.potencia_refutada_de_piso, estado := REFUTED,
    suporte := [], depende := ["w_RH.F8"], nota := "Λ_n ≥ λ > 0 (decaimento polinomial) — sob o piso de Burnol" },
  { id := "w_Beal.F1", problema := "Beal", papel := .equivalencia, nome := ``ATK.BealPartial.beal_iff_forall_bealFor, estado := VERIFIED,
    suporte := [], relacao := "EQUIVALENTE", relacaoCert := [``ATK.BealPartial.beal_iff_forall_bealFor],
    nota := "família BealFor x y z (triplo de expoentes) de w_Beal (SUBELOS_20261222.json)" },
  { id := "w_Beal.F1.1", problema := "Beal", papel := .prova, nome := ``ATK.SubelosBeal.bealFor_mdc, estado := CLOSED_MATH,
    suporte := [], depende := ["w_Beal.F1"], nota := "d ∣ mdc(x,y,z), d ∈ {3,4,5,7,11,13,17,19} — 11,43% dos triplos em 3..200" },
  { id := "w_Beal.F1.2", problema := "Beal", papel := .prova, nome := ``ATK.SubelosBeal.bealFor_mdc_regular, estado := PROOF_REQUIRED,
    suporte := [], depende := ["w_Beal.F1"], nota := "p ∣ mdc(x,y,z), p primo ímpar regular (inclui 23, 29, 31, 41, 43, 47, 53, 61, …)" },
  { id := "w_Beal.F2", problema := "Beal", papel := .equivalencia, nome := ``ATK.UnifiedObligations.beal_iff_caixas, estado := VERIFIED,
    suporte := [``ATK.SubelosBeal.caixa_mono], relacao := "EQUIVALENTE", relacaoCert := [``ATK.UnifiedObligations.beal_iff_caixas],
    nota := "família bealCaixa B (variáveis ≤ B) de w_Beal (SUBELOS_20261222.json)" },
  { id := "w_Beal.F2.1", problema := "Beal", papel := .prova, nome := ``ATK.SubelosBeal.caixa_ate_dez, estado := CLOSED_MATH,
    suporte := [], depende := ["w_Beal.F2"], nota := "B ≤ 10" },
  { id := "w_NS.F1", problema := "NS", papel := .equivalencia, nome := ``ATK.SubelosOutros.ns_iff, estado := VERIFIED,
    suporte := [], relacao := "EQUIVALENTE", relacaoCert := [``ATK.SubelosOutros.ns_iff],
    nota := "família NSDado ν u₀ (dado inicial) de w_NS (SUBELOS_20261222.json)" },
  { id := "w_NS.F1.1", problema := "NS", papel := .prova, nome := ``ATK.SubelosOutros.nsDado_zero, estado := CLOSED_MATH,
    suporte := [], depende := ["w_NS.F1"], nota := "u₀ = 0" },
  { id := "w_PNP.F1", problema := "PNP", papel := .equivalencia, nome := ``ATK.SubelosOutros.pne_np_iff, estado := VERIFIED,
    suporte := [], relacao := "EQUIVALENTE", relacaoCert := [``ATK.SubelosOutros.pne_np_iff],
    nota := "família candidato L₀ ∈ NP de w_PNP (SUBELOS_20261222.json)" },
  { id := "w_YM.F1", problema := "YM", papel := .equivalencia, nome := ``ATK.SubelosOutros.ym_iff, estado := VERIFIED,
    suporte := [], relacao := "EQUIVALENTE", relacaoCert := [``ATK.SubelosOutros.ym_iff],
    nota := "família YMGrupo N G de w_YM (SUBELOS_20261222.json)" },
  { id := "w_BSD.F1", problema := "BSD", papel := .equivalencia, nome := ``ATK.SubelosOutros.bsd_iff, estado := VERIFIED,
    suporte := [], relacao := "EQUIVALENTE", relacaoCert := [``ATK.SubelosOutros.bsd_iff],
    nota := "família BSDCurva E de w_BSD (SUBELOS_20261222.json)" },
  { id := "w_Hodge.F1", problema := "Hodge", papel := .equivalencia, nome := ``ATK.SubelosOutros.hodge_iff, estado := VERIFIED,
    suporte := [], relacao := "EQUIVALENTE", relacaoCert := [``ATK.SubelosOutros.hodge_iff],
    nota := "família HodgeGrau C V p de w_Hodge (SUBELOS_20261222.json)" }
]

def subelosSemNome : List SubeloSemNome := [
  ⟨"w_RH.F1", "Z σ₀, 1/2 < σ₀ < 1", OPEN_MATH, "nenhum semiplano Re s ≥ σ₀ < 1 é conhecido livre de zeros; cada um é consequência de RH (Z_de_rh)"⟩,
  ⟨"w_RH.F2", "f(t) = c/log(|t|+2) (de la Vallée Poussin)", PROOF_REQUIRED, "teorema publicado, não formalizado; é mais forte que largura_c"⟩,
  ⟨"w_RH.F2", "f ≡ constante δ > 0", OPEN_MATH, "equivale a Z(1 − δ)"⟩,
  ⟨"w_RH.F3", "T < 14,13", VERIFICATION_REQUIRED, "primeiro zero certificado por Arb (registro/certificados_arb), sem certificado de kernel de ausência de zeros abaixo"⟩,
  ⟨"w_RH.F3", "T finito qualquer", VERIFICATION_REQUIRED, "verificação numérica publicada até 3·10¹², fora do kernel"⟩,
  ⟨"w_RH.F4", "ε > 0,0471", VERIFICATION_REQUIRED, "‖r_N‖² suavizado em N = 10⁴ certificado em [0,046662; 0,047092] (numerics/nyman_beurling_suave_cert.*), cota superior de D_N por DN_le_residualSq; certificado numérico, não de kernel"⟩,
  ⟨"w_RH.F4", "ε → 0", OPEN_MATH, "é RH"⟩,
  ⟨"w_RH.F5", "SuaveLog C", CONVERGING, "‖r_N‖²·ln N = 1,55 (N=10) → 0,43 (N=10⁴), ainda caindo; previsão BCF 0,0462 = piso de Burnol; não fecha"⟩,
  ⟨"w_RH.F6", "D_N para N ≤ 64", VERIFICATION_REQUIRED, "Arb 384 bits com Gram de Vasyunin (registro/GRAM_SCHUR_20261223.json); D_64·ln 65 = 0,0475 contra 0,0462 previsto"⟩,
  ⟨"w_RH.F7", "pontual a_n = c/((n+2) ln(n+2))", VERIFICATION_REQUIRED, "registrado como REFUTED em SUBELOS_20261222.json sem teorema do kernel; numérico, n isolados; α_11 ≈ 6,8·10⁻⁵, α_23 ≈ 2,5·10⁻⁵: a perda pontual cai abaixo de qualquer c/(n ln n) com c ≥ 0,003 nesses n; não decide a forma assintótica"⟩,
  ⟨"w_RH.F7", "blocos diádicos a_j = c·ln 2/ln 2^{j+1}", CONVERGING, "perdas por bloco 0,78; 0,63; 0,26; 0,21; 0,19 para N = 2…32, acima de ln2/ln2N; compatível com Burnol/BCF; não provado"⟩,
  ⟨"w_RH.F8", "representação de D_N por modelo finito (Laurent/log iterado) com erro de truncamento controlado", OPEN_MATH, ""⟩,
  ⟨"w_Beal.F1", "p ∣ mdc(x,y,z), p primo irregular (37, 59, 67, 101, …)", PROOF_REQUIRED, ""⟩,
  ⟨"w_Beal.F1", "mdc(x,y,z) ≤ 2 (residual O2)", OPEN_MATH, "ATK.BealFermatRegular.beal_iff_residual_regular"⟩,
  ⟨"w_Beal.F2", "B finito qualquer", VERIFICATION_REQUIRED, "decidível (ATK.LogicaClassica: Π⁰₁); custo de decide cresce como B⁶"⟩,
  ⟨"w_NS.F1", "u₀ pequeno em Ḣ^{1/2} (Fujita–Kato)", PROOF_REQUIRED, "publicado, não formalizado"⟩,
  ⟨"w_NS.F1", "u₀ axissimétrico sem swirl", PROOF_REQUIRED, "publicado (Ukhovskii–Yudovich, Ladyzhenskaya)"⟩,
  ⟨"w_NS.F1", "u₀ grande genérico", OPEN_MATH, "é O3"⟩,
  ⟨"w_PNP.F1", "SAT ∉ P", OPEN_MATH, "equivalente a P ≠ NP com Cook–Levin, cuja linhagem está fora do ATKExtra"⟩,
  ⟨"w_PNP.F1", "SAT ∉ TIME(n^k), k fixo", OPEN_MATH, "família ∀ k após fixar SAT; nenhum k provado no modelo TM2 do kernel"⟩,
  ⟨"w_YM.F1", "qualquer G compacto simples", OPEN_MATH, "nenhum grupo com limite contínuo OS0–OS3, não gaussiano e lacuna construído; em 2D (não é o enunciado) há construções publicadas"⟩,
  ⟨"w_BSD.F1", "posto analítico ≤ 1 (parte do posto)", PROOF_REQUIRED, "Gross–Zagier–Kolyvagin + modularidade, publicados, não formalizados"⟩,
  ⟨"w_BSD.F1", "fórmula refinada para curvas específicas", PROOF_REQUIRED, "verificações publicadas para curvas de condutor pequeno; não no kernel"⟩,
  ⟨"w_BSD.F1", "posto ≥ 2", OPEN_MATH, ""⟩,
  ⟨"w_Hodge.F1", "p = 1 (Lefschetz (1,1))", PROOF_REQUIRED, "publicado; depende das construções C genuínas (WITNESS_REQUIRED)"⟩,
  ⟨"w_Hodge.F1", "p = dim − 1 (via Lefschetz forte)", PROOF_REQUIRED, "publicado"⟩,
  ⟨"w_Hodge.F1", "2 ≤ p ≤ dim − 2", OPEN_MATH, ""⟩
]
-- END SUBELOS

/-- Todos os elos: base + subelos. -/
def cadeias : List Elo := cadeiasBase ++ cadeiasSubelos

end registro

/-! ## 4. Auditoria e exportação na elaboração -/

/-- Axiomas aceitos. -/
def padrao : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor" | .quotInfo _ => "quot"

/-- Natureza de uma declaração: `prova` (termo de uma proposição), `enunciado` (o tipo termina em
`Prop`: é a definição de uma proposição) ou `construcao` (termo ou tipo construído). -/
private def natureza (ci : ConstantInfo) : CommandElabM String := liftTermElabM do
  if ← Meta.isProp ci.type then return "prova"
  let stmt ← Meta.forallTelescopeReducing ci.type fun _ b => return b.isProp
  return if stmt then "enunciado" else "construcao"

private def usados (ci : ConstantInfo) : Array Name :=
  let s := ci.type.getUsedConstants ++ (ci.value?.map Expr.getUsedConstants |>.getD #[])
  s.filter fun n => (`ATK).isPrefixOf n || (`MCore).isPrefixOf n

/-- Exporta uma declaração; devolve (json, certifica, sem axioma fora do padrão). Certifica: prova
sem axioma fora do padrão, ou construção (para papéis `habitante`, `definicao`, `reducao`).
Um enunciado nunca certifica a si mesmo. -/
private def declJson (n : Name) (p : Papel) : CommandElabM (Json × Bool × Bool) := do
  let env ← getEnv
  let some ci := env.find? n | throwError "FINAL_ROOT: declaração inexistente {n}"
  let axs ← liftCoreM (collectAxioms n)
  let fora := axs.filter fun a => !(padrao.contains a)
  let k := kindOf ci
  let nat ← natureza ci
  let tipo ← liftTermElabM (do return toString (← Meta.ppExpr ci.type))
  -- Para definições (enunciados e construções), o corpo é o enunciado exato.
  let corpo ← match ci with
    | .defnInfo d => if nat == "prova" then pure "" else
        liftTermElabM (do return toString (← Meta.ppExpr d.value))
    | _ => pure ""
  let modulo := match env.getModuleIdxFor? n with
    | some i => toString (env.header.moduleNames[i.toNat]!)
    | none => "FINAL_ROOT"
  let linha : Nat := match (← findDeclarationRanges? n) with
    | some r => r.range.pos.line
    | none => 0
  let doc := (← findDocString? env n).getD ""
  let cert := fora.isEmpty && (nat == "prova" ||
    (nat == "construcao" && (p == .habitante || p == .definicao || p == .reducao)))
  let j := Json.mkObj [
    ("nome", toJson n.toString), ("tipo_declaracao", toJson k), ("natureza", toJson nat),
    ("modulo", toJson modulo), ("linha", toJson linha), ("doc", toJson doc),
    ("enunciado", toJson tipo), ("definicao", toJson corpo),
    ("axiomas", toJson (axs.map toString).toList),
    ("axiomas_fora_do_padrao", toJson (fora.map toString).toList),
    ("usa", toJson ((usados ci).map toString).toList)]
  return (j, cert, fora.isEmpty)

/-- Auditoria de todo o registro e exportação JSON (variável de ambiente `FINAL_ROOT_EXPORT`). -/
elab "#final_root_audit" : command => do
  let mut decls : Array Json := #[]
  let mut elos : Array Json := #[]
  let mut vistos : Std.HashSet Name := {}
  let mut erros : Array String := #[]
  let ids := cadeias.map (·.id)
  for e in cadeias do
    for d in e.depende do
      unless ids.contains d do erros := erros.push s!"{e.id}: depende de id inexistente {d}"
    let nomes := e.nome :: e.suporte
    let mut certificado := false
    for n in nomes do
      let (j, cert, limpo) ← declJson n e.papel
      unless limpo do erros := erros.push s!"{e.id}: {n} usa axioma fora do padrão"
      if cert then certificado := true
      unless vistos.contains n do
        vistos := vistos.insert n
        decls := decls.push j
    for n in e.relacaoCert do
      let (j, _, limpo) ← declJson n .prova
      unless limpo do erros := erros.push s!"{e.id}: {n} (avaliação) usa axioma fora do padrão"
      unless (match j.getObjValAs? String "natureza" with | .ok v => v == "prova" | .error _ => false) do
        erros := erros.push s!"{e.id}: {n} (avaliação) não é prova"
      unless vistos.contains n do
        vistos := vistos.insert n
        decls := decls.push j
    unless ["EQUIVALENTE", "MAIS_FORTE_OU_IGUAL", "MAIS_FRACO_OU_IGUAL", "NAO_SUFICIENTE",
        "NAO_APLICAVEL", "NAO_AVALIADO"].contains e.relacao do
      erros := erros.push s!"{e.id}: relação desconhecida {e.relacao}"
    if (e.relacao != "NAO_AVALIADO" && e.relacao != "NAO_APLICAVEL") && e.relacaoCert.isEmpty then
      erros := erros.push s!"{e.id}: avaliação {e.relacao} sem teorema"
    if e.estado.exigeCertificado && !certificado then
      erros := erros.push s!"{e.id}: estado {e.estado.str} sem teorema/termo certificador"
    elos := elos.push <| Json.mkObj [
      ("id", toJson e.id), ("problema", toJson e.problema), ("papel", toJson e.papel.str),
      ("nome", toJson e.nome.toString), ("estado", toJson e.estado.str),
      ("certificado_no_kernel", toJson (e.estado.exigeCertificado && certificado)),
      ("suporte_provado_no_kernel", toJson certificado),
      ("suporte", toJson (e.suporte.map (·.toString))), ("depende", toJson e.depende),
      ("nota", toJson e.nota),
      ("relacao", toJson (if e.relacao == "NAO_AVALIADO" && !(e.papel == .eloAberto) then "NAO_APLICAVEL"
        else e.relacao)),
      ("relacao_certificado", toJson (e.relacaoCert.map (·.toString)))]
  -- Sincronia com os registros do kernel.
  for (rotulo, est) in ATK.ObligationChains.elosAbertos do
    let id := (rotulo.splitOn " ").headD ""
    match cadeias.find? (·.id == id) with
    | some e => unless e.estado.str == est do
        erros := erros.push s!"{id}: estado {e.estado.str} ≠ elosAbertos {est}"
    | none => erros := erros.push s!"{id}: elo de elosAbertos ausente do registro"
  for i in List.finRange 7 do
    let o := MCore.Terminal.obrigacoes i
    match cadeias.find? (·.id == o.nome) with
    | some e => unless e.estado == o.estado do
        erros := erros.push s!"{o.nome}: estado {e.estado.str} ≠ obrigacoes {Estado.str o.estado}"
    | none => erros := erros.push s!"{o.nome}: obrigação terminal ausente do registro"
  unless erros.isEmpty do
    throwError "FINAL_ROOT: auditoria falhou:\n{String.intercalate "\n" erros.toList}"
  let obrig := (List.finRange 7).map fun i =>
    let o := MCore.Terminal.obrigacoes i
    Json.mkObj [("nome", toJson o.nome), ("estado", toJson (Estado.str o.estado)),
      ("enunciado_fiel", toJson o.enunciadoFiel), ("falta", toJson o.falta)]
  let instr := instrumentos.map fun x => Json.mkObj [("id", toJson x.id), ("problema", toJson x.problema),
    ("caminho", toJson x.caminho), ("estado", toJson x.estado.str), ("elo", toJson x.elo), ("nota", toJson x.nota)]
  let fechadas := (List.finRange 7).countP fun i =>
    (MCore.Terminal.obrigacoes i).estado == ATK.ConvergenceLedger.ObState.CLOSED_MATH
  let out := Json.mkObj [
    ("schema", toJson "mcore.final-root.lean-export.v1"),
    ("lean_version", toJson Lean.versionString),
    ("final_root_classical", toJson s!"{fechadas}/7"),
    ("obrigacoes_terminais", toJson obrig), ("elos", toJson elos), ("declaracoes", toJson decls),
    ("subelos_sem_nome", toJson (subelosSemNome.map fun x => Json.mkObj [("familia", toJson x.familia),
      ("subelo", toJson x.subelo), ("estado", toJson x.estado.str), ("nota", toJson x.nota)])),
    ("instrumentos", toJson instr), ("axiomas_padrao", toJson (padrao.map (·.toString)))]
  match (← IO.getEnv "FINAL_ROOT_EXPORT") with
  | some p => IO.FS.writeFile p (out.pretty ++ "\n")
  | none => pure ()
  logInfo m!"FINAL_ROOT: {cadeias.length} elos, {decls.size} declarações auditadas, 0 axioma fora do padrão; clássico {fechadas}/7"

#final_root_audit

/-! ## 5. Pacotes por módulo (exportação de todas as declarações de cada módulo recuperado) -/

/-- Módulos com pacote próprio em `FINAL_ROOT/modulos/`. `ATK.HerancaRH` não entra: importa a prova
externa `grh-lean`, que não conta para fechamento. `MCore.ClosureCalculus` é do projeto raiz (Lean 4.19). -/
def modulosExportados : List Name :=
  [`ATK.IndeterminacyStates, `ATK.RiemannConcrete, `ATK.BaezDuarteBridge, `ATK.NecessidadeRH,
   `ATK.DInfinito, `ATK.RelacionalDN, `ATK.BarreiraZero, `ATK.RiemannStates, `ATK.LogarithmicLoss,
   `ATK.DiscreteLoss]

private def auxiliar (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n ||
  (match n with
   | .str _ s => ["injEq", "inj", "sizeOf_spec", "eq_def", "ext_iff"].contains s ||
       (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) || s.startsWith "match_" || s.startsWith "proof_"
   | _ => false) ||
  (match env.find? n with | some (.recInfo _) => true | _ => false)

/-- Exporta cada módulo de `modulosExportados` para `$FINAL_ROOT_MODULOS_EXPORT/<módulo>.json`. -/
elab "#final_root_modulos" : command => do
  let some dir := (← IO.getEnv "FINAL_ROOT_MODULOS_EXPORT") | logInfo "FINAL_ROOT: pacotes por módulo não exportados (sem FINAL_ROOT_MODULOS_EXPORT)"
  let env ← getEnv
  for m in modulosExportados do
    let some idx := env.getModuleIdx? m | throwError "FINAL_ROOT: módulo {m} não importado"
    let nomes := (env.header.moduleData[idx.toNat]!).constNames.filter fun n => !auxiliar env n
    let mut decls : Array Json := #[]
    let mut fora : Nat := 0
    for n in nomes do
      let (j, _, limpo) ← declJson n .prova
      unless limpo do fora := fora + 1
      decls := decls.push j
    let out := Json.mkObj [("schema", toJson "mcore.final-root.modulo.v1"), ("modulo", toJson m.toString),
      ("lean_version", toJson Lean.versionString), ("declaracoes", toJson decls),
      ("com_axioma_fora_do_padrao", toJson fora)]
    IO.FS.writeFile s!"{dir}/{m}.json" (out.pretty ++ "\n")
  logInfo m!"FINAL_ROOT: {modulosExportados.length} módulos exportados"

#final_root_modulos

end FINAL_ROOT

#print axioms FINAL_ROOT.exato
#print axioms FINAL_ROOT.exato_real
#print axioms FINAL_ROOT.produtores
#print axioms FINAL_ROOT.alvo_real
#print axioms FINAL_ROOT.classico_zero
#print axioms FINAL_ROOT.classico_trivial
#print axioms FINAL_ROOT.math_para_classico
#print axioms FINAL_ROOT.fde_nao_decide
#print axioms FINAL_ROOT.convergente_nao_fecha
#print axioms FINAL_ROOT.sem_elo_mais_fraco
#print axioms FINAL_ROOT.elo_residual
#print axioms FINAL_ROOT.rh2
#print axioms FINAL_ROOT.rh_iff_tn
#print axioms FINAL_ROOT.conflito
