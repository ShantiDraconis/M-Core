import ATK.MordellWeilGeral
import ATK.MapaLacunas
import ATK.IntegracaoFCBSDMW
import ATK.TranscodificadoresFC
import ATK.ZeroClasses.LittlewoodMu
import ATK.ZeroClasses.BDPisoExato
import ATK.ZeroClasses.LagariasHadamard
import ATK.ZeroClasses.RiemannVonMangoldt
import ATK.ZeroClasses.Hadamard
import ATK.ZeroClasses.LittlewoodRH
import ATK.DInfinito
import ATK.FechamentoO1
import ATK.BSDPortoes
import ATK.LigacaoBSDTestes
import ATK.BSDContinuationBound
import ATK.NecessidadeBD
import ATK.NecessidadeRH
import ATK.RHConvergence
import ATK.DeBruijnNewman
import ATK.DBNFechado
import ATK.UnifiedObligations
import ATK.ZeroClasses.Hipotetico

/-!
# Descarga dos elos condicionais da auditoria do FINAL_ROOT (23/12)

A auditoria `FINAL_ROOT/FINAL_ROOT.auditoria.json` marca 158 elos como `PASS_CONDICIONAL`.
Doze das hipóteses nomeadas que eles recebem já são **teoremas do kernel**, em módulos
compilados do main; a auditoria só não os ligava. Aqui elas aparecem lado a lado (seção 1) e
entram no lugar da hipótese nos elos que ainda não tinham versão incondicional nomeada (seção 2).

Os outros elos descarregados já têm versão incondicional compilada no main (por exemplo
`ATK.MapaLacunas.rh_iff_tn`, `ATK.ZeroClasses.LittlewoodMu.rh_iff_DN_classico`,
`ATK.LigacaoBSDMW.posto_iff_mod`); a tabela completa (elo condicional → prova de cada hipótese →
versão incondicional) está em `registro/DESCARGAS_CONDICIONAIS_20261223.json`.

Nada aqui fecha um enunciado terminal: são equivalências e reduções com uma hipótese a menos.
`Modularidade`, `FermatLastTheorem`, `DarmonMerel`, `HasseWeilQ` e as demais hipóteses abertas
continuam como hipóteses.

Estado: VERIFICATION_REQUIRED até o kernel compilar este módulo (não importado por `ATK.lean`).
Sem `sorry`, `admit`, `axiom` ou `native_decide`.
-/

namespace ATK.DescargaCondicionais

/-! ## 1. As doze hipóteses que já são teoremas -/

/-- `MordellWeil` (ligação L4): `ATK.MordellWeilGeral.mordellWeil`. -/
theorem mordellWeil : ATK.LigacaoBSD.MordellWeil :=
  ATK.MordellWeilGeral.mordellWeil

/-- `MordellWeilFraco`: `ATK.MordellWeilGeral.mordellWeilFraco`. -/
theorem mordellWeilFraco : ATK.BSDInvariantes.MordellWeilFraco :=
  ATK.MordellWeilGeral.mordellWeilFraco

/-- O Mordell–Weil do formal-conjectures sobre `ℚ`: `ATK.IntegracaoFCBSDMW.mordellWeilQ`. -/
theorem mordellWeilQ : ATK.FC.BSD.MordellWeilQ :=
  ATK.IntegracaoFCBSDMW.mordellWeilQ

/-- `NecessidadeRH` (fechamento de O1): `ATK.ZeroClasses.LittlewoodMu.necessidadeRH`. -/
theorem necessidadeRH : ATK.FechamentoO1.NecessidadeRH :=
  ATK.ZeroClasses.LittlewoodMu.necessidadeRH

/-- `RH_Edrei` (RH.2, CLOSED_MATH): `ATK.MapaLacunas.rh_edrei`. -/
theorem rh_edrei : ATK.ObligationChains.RH_Edrei :=
  ATK.MapaLacunas.rh_edrei

/-- As quatro máquinas transcodificadoras: `ATK.TranscodificadoresFC.transcodificadores`. -/
theorem transcodificadores : ATK.IntegracaoFCPNP.Transcodificadores :=
  ATK.TranscodificadoresFC.transcodificadores

/-- `PisoPonderado` (Q2(iii)): `ATK.ZeroClasses.BDPisoExato.pisoPonderado`. -/
theorem pisoPonderado : ATK.ZeroClasses.BDTheta.PisoPonderado :=
  ATK.ZeroClasses.BDPisoExato.pisoPonderado

/-- `RecLagarias`: `ATK.ZeroClasses.LagariasHadamard.rec_lagarias`. -/
theorem recLagarias : ATK.ZeroClasses.Lagarias.RecLagarias :=
  ATK.ZeroClasses.LagariasHadamard.rec_lagarias

/-- `RecMonotonia`: `ATK.ZeroClasses.LagariasHadamard.rec_monotonia`. -/
theorem recMonotonia : ATK.ZeroClasses.Lagarias.RecMonotonia :=
  ATK.ZeroClasses.LagariasHadamard.rec_monotonia

/-- `RiemannVonMangoldt`: `ATK.ZeroClasses.RvM.riemannVonMangoldt`. -/
theorem riemannVonMangoldt : ATK.FechamentoO1.RiemannVonMangoldt :=
  ATK.ZeroClasses.RvM.riemannVonMangoldt

/-- `HadamardXi`: `ATK.ZeroClasses.Hadamard.hadamardXi`. -/
theorem hadamardXi : ATK.FechamentoO1.HadamardXi :=
  ATK.ZeroClasses.Hadamard.hadamardXi

/-- `LittlewoodSobRH`: `ATK.ZeroClasses.LittlewoodRH.littlewoodSobRH`. -/
theorem littlewoodSobRH : ATK.FechamentoO1.LittlewoodSobRH :=
  ATK.ZeroClasses.LittlewoodRH.littlewoodSobRH

/-! ## 2. Elos condicionais com a prova no lugar da hipótese -/

/-- `ATK.BSDPortoes.clay_fiel` sem `MordellWeil`; sobra só `Modularidade`. -/
theorem clay_fiel_mod (hMod : ATK.LigacaoBSD.Modularidade) (r : ATK.LigacaoBSD.CurvaQ → Prop) :
    ATK.BSDPortoes.BSDClay (ATK.LigacaoBSD.modeloPosto r) ↔ ATK.LigacaoBSD.ClayBSD :=
  ATK.BSDPortoes.clay_fiel hMod ATK.MordellWeilGeral.mordellWeil r

/-- `ATK.LigacaoBSDTestes.taylor_of_clay` sem hipótese: `ClayBSD` dá a forma de Taylor do Clay. -/
theorem taylor_of_clay : ATK.LigacaoBSD.ClayBSD → ATK.LigacaoBSDTestes.ClayBSDTaylor :=
  ATK.LigacaoBSDTestes.taylor_of_clay ATK.MordellWeilGeral.mordellWeil

/-- `ATK.BSDContinuationBound.full_of_remaining` sem `MordellWeil`; sobram GZK, O6 e O7. -/
theorem full_of_remaining
    (hB6 : ATK.Conditional.BSD.GrossZagierKolyvagin ATK.BSDRefinada.modeloCompleto)
    (hO6 : ATK.Conditional.BSD.RankOpen ATK.BSDRefinada.modeloCompleto)
    (hO7 : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto) :
    ATK.BSDRefinada.ClayBSDCompleto :=
  ATK.BSDContinuationBound.full_of_remaining ATK.MordellWeilGeral.mordellWeil hB6 hO6 hO7

/-- `ATK.DInfinito.rh_iff_dInf_eq_zero` sem hipótese: **RH ⟺ `D_∞ = 0`**. -/
theorem rh_iff_dInf_eq_zero : RiemannHypothesis ↔ ATK.DInfinito.dInf = 0 :=
  ATK.DInfinito.rh_iff_dInf_eq_zero ATK.ZeroClasses.LittlewoodMu.necessidadeRH

/-- `ATK.FechamentoO1.entradas_iff_rh` sem hipótese: as entradas têm a força exata de RH. -/
theorem entradas_iff_rh : ATK.NecessidadeBD.EntradasNecessidade ↔ RiemannHypothesis :=
  ATK.FechamentoO1.entradas_iff_rh ATK.ZeroClasses.LittlewoodMu.necessidadeRH

/-- O campo `deducao` de `NecessidadeRH` com as quatro provas no lugar das quatro hipóteses
(Riemann–von Mangoldt, Hadamard para `ξ`, Littlewood sob RH e a própria necessidade). -/
theorem deducao : RiemannHypothesis → ATK.NecessidadeBD.EntradasNecessidade :=
  ATK.FechamentoO1.NecessidadeRH.deducao ATK.ZeroClasses.LittlewoodMu.necessidadeRH
    ATK.ZeroClasses.RvM.riemannVonMangoldt ATK.ZeroClasses.Hadamard.hadamardXi
    ATK.ZeroClasses.LittlewoodRH.littlewoodSobRH

/-! ## 3. Hipóteses sem nome nos condicionais restantes

Nos condicionais cuja hipótese não tinha nome (a auditoria só via a cabeça: `Iff`, `BddBelow`,
`Exists`…), a hipótese fechada recebe aqui um nome e o elo é reescrito com ele. Quando a hipótese
já é teorema, a prova entra no lugar dela. -/

/-- `ATK.NecessidadeBD.necessidade_de_entradas` com `RH → EntradasNecessidade` provado
(`ATK.ZeroClasses.LittlewoodMu.entradas`): **RH ⇒ `D_N → 0`**, sem hipótese. -/
theorem necessidade_de_entradas :
    RiemannHypothesis → Filter.Tendsto ATK.Conditional.Riemann.DN Filter.atTop (nhds 0) :=
  ATK.NecessidadeBD.necessidade_de_entradas ATK.ZeroClasses.LittlewoodMu.entradas

/-- `ATK.RHConvergence.rh_iff_limit_zero_of_criterion` com o critério provado
(`ATK.NecessidadeRH.bdDistSq_iff_rh`): **RH ⟺ `⨅ N, bdDistSq N = 0`**, sem hipótese. -/
theorem rh_iff_iInf_bdDistSq : RiemannHypothesis ↔ (⨅ N, ATK.Riemann.bdDistSq N) = 0 :=
  ATK.RHConvergence.rh_iff_limit_zero_of_criterion ATK.NecessidadeRH.bdDistSq_iff_rh

/-- de Bruijn (1950): o conjunto `S = {t | H_t só tem zeros reais}` não é vazio (`Λ ≤ 1/2`).
Publicado, não formalizado no kernel. -/
def DeBruijnNaoVazio : Prop := ATK.DBN.S.Nonempty

/-- Newman (1976): `S` é limitado inferiormente (`Λ > −∞`). Publicado, não formalizado no kernel. -/
def NewmanLimitado : Prop := BddBelow ATK.DBN.S

/-- de Bruijn (1950): `S` é fechado para cima. Publicado, não formalizado no kernel. -/
def DeBruijnMonotono : Prop := ∀ s ∈ ATK.DBN.S, ∀ t : ℝ, s ≤ t → t ∈ ATK.DBN.S

/-- Rodgers–Tao (2020): `Λ ≥ 0`, para o `Λ` de `ATK.DBN`. Publicado, não formalizado no kernel. -/
def RodgersTaoDBN : Prop := 0 ≤ ATK.DBN.Lambda

/-- `ATK.DBN.rh_iff_Lambda_le_zero` com `IsClosed S` provado (`ATK.DBNF.isClosed_S`, Hurwitz) e as
três hipóteses restantes nomeadas. -/
theorem rh_iff_Lambda_le_zero (h₁ : DeBruijnNaoVazio) (h₂ : NewmanLimitado)
    (h₃ : DeBruijnMonotono) : RiemannHypothesis ↔ ATK.DBN.Lambda ≤ 0 :=
  ATK.DBN.rh_iff_Lambda_le_zero h₁ h₂ ATK.DBNF.isClosed_S h₃

/-- `ATK.DBN.rh_iff_Lambda_eq_zero` com `IsClosed S` provado e as quatro hipóteses nomeadas. -/
theorem rh_iff_Lambda_eq_zero (h₁ : DeBruijnNaoVazio) (h₂ : NewmanLimitado)
    (h₃ : DeBruijnMonotono) (h₄ : RodgersTaoDBN) : RiemannHypothesis ↔ ATK.DBN.Lambda = 0 :=
  ATK.DBN.rh_iff_Lambda_eq_zero h₁ h₂ ATK.DBNF.isClosed_S h₃ h₄

/-- `ATK.DBN.Lambda_le_zero_of_rh` com a hipótese nomeada. -/
theorem Lambda_le_zero_of_rh (h₂ : NewmanLimitado) : RiemannHypothesis → ATK.DBN.Lambda ≤ 0 :=
  ATK.DBN.Lambda_le_zero_of_rh h₂

/-- `ATK.DBN.rh_todo_t` com a hipótese nomeada. -/
theorem rh_todo_t (h₃ : DeBruijnMonotono) (h : RiemannHypothesis) {t : ℝ} (ht : 0 ≤ t) :
    ∀ z : ℂ, ATK.DBN.H t z = 0 → z.im = 0 :=
  ATK.DBN.rh_todo_t h₃ h ht

/-- Um zero fora da faixa crítica com parte real irracional (lado de refutação). -/
def RamoIrracional : Prop :=
  ∃ ρ, ATK.ZeroClasses.Zeta.ForaCritico ρ ∧ ATK.ZeroClasses.IrrRe riemannZeta ρ

/-- Um zero fora da faixa crítica com parte real racional (lado de refutação). -/
def RamoRacional : Prop :=
  ∃ ρ, ATK.ZeroClasses.Zeta.ForaCritico ρ ∧ ATK.ZeroClasses.RatRe riemannZeta ρ

/-- Margem positiva uniforme de `D_N` (lado de refutação). -/
def MargemDN : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ε ≤ ATK.Conditional.Riemann.DN N

theorem ramo_irracional_refuta : RamoIrracional → ¬RiemannHypothesis :=
  ATK.ZeroClasses.Hipotetico.ramo_irracional_refuta

theorem ramo_racional_refuta : RamoRacional → ¬RiemannHypothesis :=
  ATK.ZeroClasses.Hipotetico.ramo_racional_refuta

theorem margem_refuta (h : MargemDN) : ¬RiemannHypothesis :=
  Exists.elim h fun ε hε => ATK.UnifiedObligations.rh_refutacao_de_margem ε hε.1 hε.2

/-- `ATK.UnifiedObligations.rh_lado_refutacao` com a hipótese pelo nome do registro: `¬ RH.4`. -/
theorem dinf_refuta : ¬ATK.ObligationChains.RH_DInf → ¬RiemannHypothesis :=
  ATK.UnifiedObligations.rh_lado_refutacao

end ATK.DescargaCondicionais

#print axioms ATK.DescargaCondicionais.mordellWeil
#print axioms ATK.DescargaCondicionais.mordellWeilFraco
#print axioms ATK.DescargaCondicionais.mordellWeilQ
#print axioms ATK.DescargaCondicionais.necessidadeRH
#print axioms ATK.DescargaCondicionais.rh_edrei
#print axioms ATK.DescargaCondicionais.transcodificadores
#print axioms ATK.DescargaCondicionais.pisoPonderado
#print axioms ATK.DescargaCondicionais.recLagarias
#print axioms ATK.DescargaCondicionais.recMonotonia
#print axioms ATK.DescargaCondicionais.riemannVonMangoldt
#print axioms ATK.DescargaCondicionais.hadamardXi
#print axioms ATK.DescargaCondicionais.littlewoodSobRH
#print axioms ATK.DescargaCondicionais.clay_fiel_mod
#print axioms ATK.DescargaCondicionais.taylor_of_clay
#print axioms ATK.DescargaCondicionais.full_of_remaining
#print axioms ATK.DescargaCondicionais.rh_iff_dInf_eq_zero
#print axioms ATK.DescargaCondicionais.entradas_iff_rh
#print axioms ATK.DescargaCondicionais.deducao
#print axioms ATK.DescargaCondicionais.necessidade_de_entradas
#print axioms ATK.DescargaCondicionais.rh_iff_iInf_bdDistSq
#print axioms ATK.DescargaCondicionais.rh_iff_Lambda_le_zero
#print axioms ATK.DescargaCondicionais.rh_iff_Lambda_eq_zero
#print axioms ATK.DescargaCondicionais.Lambda_le_zero_of_rh
#print axioms ATK.DescargaCondicionais.rh_todo_t
#print axioms ATK.DescargaCondicionais.ramo_irracional_refuta
#print axioms ATK.DescargaCondicionais.ramo_racional_refuta
#print axioms ATK.DescargaCondicionais.margem_refuta
#print axioms ATK.DescargaCondicionais.dinf_refuta
