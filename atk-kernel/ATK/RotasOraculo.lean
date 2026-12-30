import ATK.QuantitativeClosure
import ATK.Conditional.Riemann
import ATK.UnifiedObligations
import ATK.BSDContinuationBound
import ATK.BSDRefinada
import ATK.ProducerExactness
import ATK.DarmonMerelSeis
import ATK.UMRFBSDAttack
import ATK.SD001BSDResidualThreshold

/-!
# Rotas do oráculo: a sequência exata até o kernel aceitar cada dependência

Cada teorema `rota_X` compõe peças que o kernel já aceitou e conclui a obrigação `X` do registro
(`registro/GLOBAL_STATE.json`) a partir de um único elo que falta, posto como hipótese. Nada aqui
é axioma nem `sorry`: o elo continua aberto, e a obrigação só muda de estado quando alguém provar o
elo com prova interna aceita pelo kernel. A tabela completa (passos, arquivos, estado no kernel e
classe de cada elo) está em `registro/ROTAS_ORACULO.md`, gerada por `mcnf/oraculo_rotas.py`.
-/

set_option autoImplicit false

namespace ATK.RotasOraculo

/-- O1: o elo é um `Parameter` (uma cota `K` para a energia), que equivale a O1 (`inhabited_iff`). -/
theorem rota_O1 (h : Nonempty ATK.QuantitativeClosure.Parameter) :
    ATK.Conditional.Riemann.UniformLogBound :=
  ATK.QuantitativeClosure.inhabited_iff.mp h

/-- O1m: pelo mesmo elo de O1, com `DN_tendsto_zero`. -/
theorem rota_O1m (h : Nonempty ATK.QuantitativeClosure.Parameter) :
    Filter.Tendsto ATK.Conditional.Riemann.DN Filter.atTop (nhds 0) :=
  ATK.Conditional.Riemann.DN_tendsto_zero (rota_O1 h)

/-- O2: o elo é a exclusão em toda caixa finita `B` (cada caixa é decidível; todas juntas são Beal). -/
theorem rota_O2 (h : ∀ B, ATK.UnifiedObligations.bealCaixa B) :
    ATK.BealFermatDescent.ExclusaoResidualDescida :=
  ATK.UnifiedObligations.O2_lado_prova h

/-- O4: o elo é `PneNPQ` do modelo genuíno, que equivale a O4 (`pnp_separate_exact`). -/
theorem rota_O4 (h : ATK.Conditional.PvsNP.PneNPQ ATK.ModeloPNP.modeloPNP) :
    ATK.Conditional.PvsNP.SATNotInP ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT :=
  ATK.ProducerExactness.pnp_separate_exact.mp h

/-- O6: os elos são as duas direções do posto (≥ 2) no modelo completo. -/
theorem rota_O6 (hU : ATK.SD001BSDResidualThreshold.UpperRank ATK.BSDRefinada.modeloCompleto)
    (hL : ATK.SD001BSDResidualThreshold.LowerRank ATK.BSDRefinada.modeloCompleto) :
    ATK.Conditional.BSD.RankOpenQ ATK.BSDRefinada.modeloCompleto :=
  ATK.SD001BSDResidualThreshold.genuine_R05_directions.mpr ⟨hU, hL⟩

/-- O7: o elo é a fórmula refinada para toda curva elíptica sobre `ℚ`. -/
theorem rota_O7
    (h : ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ATK.BSDRefinada.FormulaRefinada E) :
    ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto :=
  ATK.BSDRefinada.refinedOpen_iff.mpr h

/-- Mod: pelo mesmo elo de O7, com `modularidade_of_refined`. -/
theorem rota_Mod
    (h : ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ATK.BSDRefinada.FormulaRefinada E) :
    ATK.LigacaoBSD.Modularidade :=
  ATK.BSDContinuationBound.modularidade_of_refined (rota_O7 h)

/-- B6: o elo é o enunciado de posto de Clay (`ClayBSD`), que contém B6 (`classical_rank_iff_directions`). -/
theorem rota_B6 (h : ATK.LigacaoBSD.ClayBSD) :
    ATK.Conditional.BSD.GrossZagierKolyvagin ATK.BSDRefinada.modeloCompleto :=
  (ATK.UMRFBSDAttack.classical_rank_iff_directions.mp h).1

/-- B8: os elos são as famílias reduzidas de Darmon–Merel (`darmonMerel_iff_reduzido`). -/
theorem rota_B8
    (h : (ATK.DarmonMerelReducao.DMSq 9 ∧
          ∀ p : ℕ, p.Prime → 5 ≤ p → ATK.DarmonMerelReducao.DMSq p) ∧
        (ATK.DarmonMerelReducao.DMCube 4 ∧
          ∀ p : ℕ, p.Prime → 5 ≤ p → ATK.DarmonMerelReducao.DMCube p)) :
    ATK.BealDarmonMerel.DarmonMerel :=
  ATK.DarmonMerelSeis.darmonMerel_iff_reduzido.mpr h

end ATK.RotasOraculo

#print axioms ATK.RotasOraculo.rota_O1
#print axioms ATK.RotasOraculo.rota_O1m
#print axioms ATK.RotasOraculo.rota_O2
#print axioms ATK.RotasOraculo.rota_O4
#print axioms ATK.RotasOraculo.rota_O6
#print axioms ATK.RotasOraculo.rota_O7
#print axioms ATK.RotasOraculo.rota_Mod
#print axioms ATK.RotasOraculo.rota_B6
#print axioms ATK.RotasOraculo.rota_B8
