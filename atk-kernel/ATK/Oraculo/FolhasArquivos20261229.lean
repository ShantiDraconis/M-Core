import ATK.Oraculo.Parametros20261229
import ATK.PonteModularCurva32

/-!
# Folhas preenchidas pelos arquivos do usuário (29/12/2026)

Varredura dos repositórios ShantiDraconis (registro `registro/oraculo/FOLHAS_ARQUIVOS_20261229.json`).
Nenhum arquivo traz uma prova interna, só com axiomas padrão, de uma das 11 folhas. O que os
arquivos trazem de novo para as peças é a curva `y² = x³ − x` (`ATK.PonteModularCurva32`):
o posto analítico do modelo completo é 0 nela, então as peças B6 e O6 dessa curva valem.

* `postoAnalitico_E32`: `postoAnalitico (y² = x³ − x) = 0`, de `existe_continuacao` e
  `bsd_posto_curva32_incondicional` (toda continuação tem ordem 0 em `s = 1`).
* `pecaB6_E32`, `pecaO6_E32`, `R_BSD₁_E32`: as peças de B6 e O6 e o funcional `R_BSD₁ = 0` nessa curva.

Uma curva não fecha `bsdB6` nem `bsdO6`, que pedem todas as curvas.
-/

namespace ATK.Oraculo.FolhasArquivos

open ATK.L4Base

/-- A curva `y² = x³ − x` como curva elíptica do modelo completo. -/
abbrev curva32 : ATK.BSDRefinada.modeloCompleto.Curve := ⟨E32, E32_eliptica⟩

/-- **Posto analítico 0** em `y² = x³ − x`, no modelo completo. -/
theorem postoAnalitico_E32 : ATK.LigacaoBSD.postoAnalitico curva32 = 0 := by
  classical
  have h : ∃ F : ℂ → ℂ, ATK.LigacaoBSD.Continuacao E32 F :=
    ⟨_, ATK.PonteModularCurva32.existe_continuacao⟩
  unfold ATK.LigacaoBSD.postoAnalitico
  rw [dif_pos h]
  have hord := (ATK.PonteModularCurva32.bsd_posto_curva32_incondicional (Classical.choose_spec h)).2
  rw [hord, ATK.LigacaoBSDTestes.posto_curva32]
  rfl

theorem rank_E32 : ATK.BSDRefinada.modeloCompleto.rank curva32 = 0 := by
  change (ATK.LigacaoBSD.postoMW E32).toNat = 0
  rw [E32, ATK.LigacaoBSDTestes.posto_curva32]; rfl

/-- Peça de B6 (posto analítico ≤ 1) na curva `y² = x³ − x`. -/
theorem pecaB6_E32 :
    ATK.Oraculo.Coexistencia.PecaB6 ATK.BSDRefinada.modeloCompleto curva32 := by
  intro _
  change ATK.BSDRefinada.modeloCompleto.rank curva32 = ATK.LigacaoBSD.postoAnalitico curva32
  rw [rank_E32, postoAnalitico_E32]

/-- Peça de O6 (posto analítico ≥ 2) na curva `y² = x³ − x`: vale por vacuidade, pois o posto
analítico é 0. -/
theorem pecaO6_E32 :
    ATK.Oraculo.Coexistencia.PecaO6 ATK.BSDRefinada.modeloCompleto curva32 := by
  intro h
  change 2 ≤ ATK.LigacaoBSD.postoAnalitico curva32 at h
  rw [postoAnalitico_E32] at h
  omega

/-- `R_BSD₁ = 0` em `y² = x³ − x`. -/
theorem R_BSD₁_E32 : ATK.Oraculo.Parametros.R_BSD₁ curva32 = 0 :=
  (ATK.Oraculo.Parametros.R_BSD₁_eq_zero_iff curva32).mpr (pecaB6_E32 (by
    change ATK.LigacaoBSD.postoAnalitico curva32 ≤ 1; rw [postoAnalitico_E32]; omega))

end ATK.Oraculo.FolhasArquivos
