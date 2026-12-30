import ATK.EnunciadosOficiais
import ATK.YMFidelidade
import ATK.MordellWeilGeral
import ATK.ObligationsClosed
import ATK.NSCriterio

/-!
# FINAL_ROOT_CLAY_BEAL: segunda especificação de fechamento

Alvo distinto de `FINAL_ROOT`, que fica inalterado (BSD refinada, as dez testemunhas). Aqui o alvo
são os seis problemas do Clay ainda abertos em 2000, cada um no seu enunciado oficial, mais Beal:

| linha | enunciado |
|---|---|
| RH | `RiemannHypothesis` |
| Beal | `BealConjectureQ` |
| Navier–Stokes | enunciado (A) do Clay (`EnunciadosOficiais.NS`) |
| P vs NP | `classePQ ≠ classeNPQ` sobre máquinas de Turing |
| BSD | enunciado de Wiles para o Clay: a ordem de anulação de `L(E,s)` em `s = 1` é o posto (`ClayBSD`), sem a fórmula refinada |
| Hodge | `HodgeOficial C`, relativo às três construções `C` ausentes da Mathlib |
| Yang–Mills | núcleo `YMNucleo` (Wightman, não gaussiana, lacuna `Δ > 0`) |

Obrigações de matemática nova (seis): R01 Beal (`ExclusaoResidualDescida`), R02 NS (cota a priori
de enstrofia), R03 SAT ∉ P, R04 Hodge em codimensão média, R05 BSD com posto analítico ≥ 2,
R06 `YMNucleo`. Teoremas conhecidos ainda não formalizados (três): Lefschetz (`KnownCases`),
Gross–Zagier–Kolyvagin, modularidade de toda curva elíptica sobre `ℚ`. Entram como termos as pontes
já certificadas: B3 (`NSCriterio.criterio`), Cook–Levin (`ObligationsClosed.B4`), Mordell–Weil.

`fecha` compõe o alvo a partir de RH, das seis obrigações e dos três teoremas; `de_sete` mostra
que o `Sete` original implica o alvo reduzido. Nenhum habitante das obrigações é afirmado aqui.
-/

namespace ATK.FinalRootClayBeal

/-- **Alvo reduzido**: RH, Beal, NS, P vs NP, BSD (parte do posto), Hodge relativo a `C` e o núcleo
de Yang–Mills. -/
def FINAL_ROOT_CLAY_BEAL (C : ATK.HodgeOficial.ConstrucoesHodge) : Prop :=
  ATK.EnunciadosOficiais.RH ∧ ATK.EnunciadosOficiais.Beal ∧ ATK.EnunciadosOficiais.NS ∧
    ATK.EnunciadosOficiais.PNP ∧ ATK.LigacaoBSD.ClayBSD ∧ ATK.EnunciadosOficiais.Hodge C ∧
    ATK.YMOficial.YMNucleo

/-- As seis obrigações de matemática nova (R01–R06). -/
structure ObrigacoesNovas (C : ATK.HodgeOficial.ConstrucoesHodge) : Prop where
  r01 : ATK.Termos.Beal.produtor
  r02 : ATK.Termos.NS.produtorO3 ATK.LigacaoNS.modeloNS
  r03 : ATK.Termos.PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  r04 : ATK.Termos.Hodge.produtorO5 (ATK.HodgeOficial.modelo C)
  r05 : ATK.Termos.BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  r06 : ATK.YMOficial.YMNucleo

/-- Os três teoremas conhecidos que ainda faltam formalizar. -/
structure TeoremasConhecidos (C : ATK.HodgeOficial.ConstrucoesHodge) : Prop where
  lefschetz : ATK.Termos.Hodge.ponteB5 (ATK.HodgeOficial.modelo C)
  grossZagierKolyvagin : ATK.Termos.BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  modularidade : ATK.LigacaoBSD.Modularidade

/-- **Composição do alvo reduzido**: RH, as seis obrigações e os três teoremas conhecidos dão
`FINAL_ROOT_CLAY_BEAL C`. B3, Cook–Levin e Mordell–Weil entram como termos já provados. -/
theorem fecha {C : ATK.HodgeOficial.ConstrucoesHodge} (rh : ATK.Termos.RH.produtorQ)
    (o : ObrigacoesNovas C) (k : TeoremasConhecidos C) : FINAL_ROOT_CLAY_BEAL C := by
  have hBSD : ATK.Conditional.BSD.BSDRankQ ATK.BSDRefinada.modeloCompleto :=
    ATK.Conditional.BSD.bsd_rank_conditional k.grossZagierKolyvagin o.r05
  have hPosto : ATK.Conditional.BSD.BSDRankQ ATK.BSDRefinada.modeloCompleto ↔
      ATK.LigacaoBSD.ClayBSD :=
    ATK.LigacaoBSD.posto_iff k.modularidade ATK.MordellWeilGeral.mordellWeil _
  have hNS : ATK.Conditional.NavierStokes.ClayStatementA ATK.LigacaoNS.modeloNS :=
    ATK.Termos.NS.fecha (M := ATK.LigacaoNS.modeloNS) ATK.NSCriterio.criterio o.r02
  have hPNP : ATK.Conditional.PvsNP.PneNPQ ATK.ModeloPNP.modeloPNP :=
    ATK.Termos.PNP.fecha (M := ATK.ModeloPNP.modeloPNP) (s := ATK.ModeloPNP.SAT)
      ATK.ObligationsClosed.B4 o.r03
  unfold FINAL_ROOT_CLAY_BEAL
  exact ⟨ATK.Termos.RH.fecha rh, ATK.Termos.Beal.fecha o.r01,
    ATK.EnunciadosOficiais.ns_iff_clay.mpr hNS, ATK.EnunciadosOficiais.pnp_iff_modelo.mpr hPNP,
    hPosto.mp hBSD,
    (ATK.EnunciadosOficiais.hodge_iff_modelo C).mpr (ATK.Termos.Hodge.fecha k.lefschetz o.r04),
    o.r06⟩

/-- O alvo original dos sete enunciados implica o alvo reduzido: a BSD completa contém a parte do
posto, e o enunciado de Yang–Mills com qualquer critério de correspondência contém o núcleo. -/
theorem de_sete {C : ATK.HodgeOficial.ConstrucoesHodge}
    {Corr : ATK.EnunciadosOficiais.Correspondencia}
    (h : ATK.EnunciadosOficiais.Sete C Corr) : FINAL_ROOT_CLAY_BEAL C := by
  unfold ATK.EnunciadosOficiais.Sete at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold FINAL_ROOT_CLAY_BEAL
  exact ⟨h1, h2, h3, h4, And.left h5, h6, ATK.EnunciadosOficiais.ym_nucleo Corr h7⟩

end ATK.FinalRootClayBeal

#print axioms ATK.FinalRootClayBeal.fecha
#print axioms ATK.FinalRootClayBeal.de_sete
