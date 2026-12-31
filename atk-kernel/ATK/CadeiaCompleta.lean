import ATK.BSDContinuationBound
import Mathlib.Basic.ENNReal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import ATK.FinalRootSpec
import ATK.PonteNS
import ATK.MordellWeilGeral
import ATK.Obstrucoes
import ATK.ObstrucoesNSYM
import ATK.ResiduoYM

/-!
# A cadeia completa: `FINAL_ROOT` real ⟺ metadados ∧ pontes publicadas ∧ sete obstruções vazias

`ATK.FinalRootSpec.final_root_real_nonempty_iff` reduz o `FINAL_ROOT` real às lacunas
`ATK.ClosedMathReal.Lacunas` (oito produtores e seis pontes). `ATK.ClosedMathReal.closedMath_real` dá
só o sentido lacunas ⇒ enunciados. Aqui:

* `lacunas_iff`: **lacunas ⟺ pontes ∧ os sete enunciados**, dadas duas pontes recíprocas
  publicadas, `ATK.PonteNS.EnstrofiaGlobal` (Tao, arXiv:1108.1165, Cor. 11.1) e
  `ATK.ResiduoYM.OSConverse` (Osterwalder–Schrader 1973; Glimm–Jaffe cap. 6). B3
  (`ATK.NSCriterio.criterio`) e Mordell–Weil (`ATK.MordellWeilGeral.mordellWeil`) já estão no kernel e
  saem das pontes. Nenhum produtor é mais forte que o seu problema.
* `alvo_iff_sem_obstrucoes`: os sete enunciados ⟺ os sete espaços de obstrução vazios (com a
  modularidade, para ligar o BSD real ao modelo).
* `final_root_iff_sem_obstrucoes`: **`FINAL_ROOT` real habitado ⟺ metadados ∧ pontes ∧ sete
  obstruções vazias**.
* `refutacao_esvazia` e as formas por problema: **um único habitante de qualquer obstrução esvazia o
  `FINAL_ROOT` real**, sem nenhuma ponte como hipótese.

Os espaços de obstrução: RH, `ATK.ForaDaLinha.ZeroFora` (zero não trivial fora da reta); Beal, solução
primitiva com expoentes ≥ 3; NS, dado de Schwartz de divergência nula sem solução global suave de
energia limitada (com B3, vira explosão da enstrofia: `explosao_de_obstrucao`); P vs NP, SAT em P;
BSD, curva com posto analítico ≠ posto ou sem a fórmula refinada; Hodge, classe de Hodge não algébrica;
Yang–Mills, grupo compacto simples sem teoria quântica com lacuna.

Isto é a cadeia, não o fechamento: **CLOSED_MATH continua false**.
-/

open scoped ENNReal

namespace ATK.CadeiaCompleta

open ATK.ClosedMathReal

/-- As pontes publicadas que ainda entram nas lacunas (B3 e Mordell–Weil já estão no kernel). -/
structure Pontes (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop where
  modularidade : ATK.LigacaoBSD.Modularidade
  bsdB6 : ATK.Termos.BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  hodgeB5 : ATK.Termos.Hodge.ponteB5 H
  ymB7 : ATK.Termos.YM.ponteB7 Y

/-- **Exatidão das lacunas**: com as duas recíprocas publicadas, as lacunas são exatamente as pontes e os
sete enunciados. -/
theorem lacunas_iff {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y) :
    Lacunas H Y ↔ Pontes H Y ∧ ClosedMathRealAlvo H Y := by
  constructor
  · intro L
    exact ⟨⟨L.modularidade, L.bsdB6, L.hodgeB5, L.ymB7⟩, closedMath_real L⟩
  · intro hPA
    obtain ⟨P, hA⟩ := hPA
    obtain ⟨⟨hRH, hBeal, hNS, hPNP, hBSD⟩, hH, hY⟩ := hA
    have hFull : ATK.Conditional.BSD.BSDFull ATK.BSDRefinada.modeloCompleto :=
      (ATK.BSDRefinada.bsdFull_iff P.modularidade ATK.MordellWeilGeral.mordellWeil).mpr hBSD
    obtain ⟨_, h6, h7⟩ := (ATK.Termos.BSD.decomposicao ATK.BSDRefinada.modeloCompleto).mp hFull
    exact
      { rh := lacuna_rh_iff.mpr hRH
        beal := lacuna_beal_iff.mpr hBeal
        nsB3 := ATK.NSCriterio.criterio
        nsO3 := ATK.PonteNS.cota_de_clayA hE (ATK.LigacaoNS.clayA_iff.mpr hNS)
        pnp := lacuna_pnp_iff.mpr hPNP
        modularidade := P.modularidade
        mordellWeil := ATK.MordellWeilGeral.mordellWeil
        bsdB6 := P.bsdB6
        bsdO6 := h6
        bsdO7 := h7
        hodgeB5 := P.hodgeB5
        hodgeO5 := ((ATK.Termos.Hodge.decomposicao H).mp hH).2
        ymB7 := P.ymB7
        ymO8 := ATK.ResiduoYM.O8_de_clay hC hY }

/-- **Exatidão das lacunas**: com as duas recíprocas publicadas, as lacunas são exatamente as pontes e os
sete enunciados. -/
theorem lacunas_iffQ {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y) :
    LacunasQ H Y ↔ Pontes H Y ∧ ClosedMathRealAlvo H Y :=
  lacunasQ_iff.trans (lacunas_iff hE hC)

/-- **`FINAL_ROOT` real ⟺ metadados ∧ pontes ∧ sete enunciados.** -/
theorem final_root_real_iff {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y) (c f pr e : Prop) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) ↔
      c ∧ f ∧ pr ∧ e ∧ Pontes H Y ∧ ClosedMathRealAlvo H Y :=
  (ATK.FinalRootSpec.final_root_real_nonempty_iff H Y c f pr e).trans
    (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => lacunas_iff hE hC)

/-! ## Os sete espaços de obstrução dos enunciados reais -/

/-- Obstrução de NS (A): `ν > 0` e um dado de Schwartz de divergência nula sem solução global suave de
energia limitada. -/
def ObstrucaoNS : Prop :=
  ∃ ν : ℝ, 0 < ν ∧ ∃ u₀ : SchwartzMap ATK.LigacaoNS.E3 ATK.LigacaoNS.E3,
    (∀ x, ATK.LigacaoNS.div u₀ x = 0) ∧ ¬ ∃ U P, ATK.LigacaoNS.SolucaoGlobal ν u₀ U P

theorem ns_iff_sem_obstrucao : NSReal ↔ ¬ ObstrucaoNS := by
  constructor
  · rintro h ⟨ν, hν, u₀, hdiv, hg⟩
    exact hg (h ν hν u₀ hdiv)
  · intro h ν hν u₀ hdiv
    exact Classical.byContradiction fun hg => h ⟨ν, hν, u₀, hdiv, hg⟩

/-- Com B3 (no kernel), um habitante da obstrução de NS é uma explosão da enstrofia num tempo finito. -/
theorem explosao_de_obstrucao (o : ObstrucaoNS) :
    ∃ d, ATK.LigacaoNS.Admissivel d ∧ ∃ T : ℝ, 0 < T ∧ ATK.LigacaoNS.modeloNS.SmoothOn d T ∧
      ∀ B : ℝ, ∃ t ∈ Set.Ico 0 T, B < ATK.LigacaoNS.modeloNS.enstrophy d t := by
  obtain ⟨ν, hν, u₀, hdiv, hg⟩ := o
  have hd : ATK.LigacaoNS.Admissivel (ν, ⇑u₀) := ⟨hν, ⟨u₀, rfl⟩, hdiv⟩
  exact ⟨(ν, ⇑u₀), hd, ATK.NSCriterio.criterio (ν, ⇑u₀) hd hg⟩

/-- Com B3 (no kernel), um habitante da obstrução de NS é uma explosão da enstrofia num tempo finito. -/
theorem explosao_de_obstrucaoQ (o : ObstrucaoNS) :
    ∃ d, ATK.LigacaoNS.Admissivel d ∧ ∃ T : ℝ, 0 < T ∧ ATK.LigacaoNS.modeloNS.SmoothOn d T ∧
      ∀ B : ℝ, ∃ t ∈ Set.Ico 0 T, B < ATK.LigacaoNS.modeloNS.enstrophy d t := by
  first
  | exact explosao_de_obstrucao
  | (apply explosao_de_obstrucao <;> assumption)

/-- Obstrução de P ≠ NP: SAT em P (máquinas de Turing da Mathlib). -/
def ObstrucaoPNP : Prop := ATK.ModeloPNP.SAT ∈ ATK.ModeloPNP.modeloPNP.P

theorem pnp_iff_sem_obstrucao : ATK.LigacaoPNP.PneNP ↔ ¬ ObstrucaoPNP :=
  lacuna_pnp_iff.symm

/-- BSD completo (Clay + fórmula refinada) ⟺ obstrução vazia, com a modularidade (Mordell–Weil no kernel). -/
theorem bsd_iff_sem_obstrucao (hMod : ATK.LigacaoBSD.Modularidade) :
    ATK.BSDRefinada.ClayBSDCompleto ↔
      ¬ ATK.Obstrucoes.ObstrucaoBSD ATK.BSDRefinada.modeloCompleto :=
  (ATK.BSDRefinada.bsdFull_iff hMod ATK.MordellWeilGeral.mordellWeil).symm.trans
    (ATK.Obstrucoes.bsd_iff_sem_obstrucao ATK.BSDRefinada.modeloCompleto)

/-- As sete obstruções vazias. -/
abbrev SemObstrucoes (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop :=
  (IsEmpty ATK.ForaDaLinha.ZeroFora ∧
    (∀ a b c x y z, ¬ ATK.Obstrucoes.ObstrucaoBeal a b c x y z) ∧
    ¬ ObstrucaoNS ∧ ¬ ObstrucaoPNP ∧
    ¬ ATK.Obstrucoes.ObstrucaoBSD ATK.BSDRefinada.modeloCompleto) ∧
  ¬ ATK.Obstrucoes.ObstrucaoHodge H ∧ ¬ ATK.Obstrucoes.ObstrucaoYM Y

/-- **Os sete enunciados ⟺ as sete obstruções vazias.** -/
theorem alvo_iff_sem_obstrucoes {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} (hMod : ATK.LigacaoBSD.Modularidade) :
    ClosedMathRealAlvo H Y ↔ SemObstrucoes H Y := by
  unfold ClosedMathRealAlvo EnunciadosReais
  exact and_congr
    (and_congr ATK.ForaDaLinha.riemann_iff_vazio
      (and_congr ATK.Obstrucoes.beal_iff_sem_obstrucao
        (and_congr ns_iff_sem_obstrucao (and_congr pnp_iff_sem_obstrucao (bsd_iff_sem_obstrucao hMod)))))
    (and_congr (ATK.Obstrucoes.hodge_iff_sem_obstrucao H) (ATK.Obstrucoes.ym_iff_sem_obstrucao Y))

/-- **A cadeia completa**: `FINAL_ROOT` real habitado ⟺ metadados ∧ pontes publicadas ∧ as sete
obstruções vazias. -/
theorem final_root_iff_sem_obstrucoes {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y) (c f pr e : Prop) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) ↔
      c ∧ f ∧ pr ∧ e ∧ Pontes H Y ∧ SemObstrucoes H Y :=
  (final_root_real_iff hE hC c f pr e).trans
    (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun P => alvo_iff_sem_obstrucoes P.modularidade)

/-! ## Refutação: um habitante de qualquer obstrução esvazia o `FINAL_ROOT` real (sem pontes) -/

/-- Todo testemunho do `FINAL_ROOT` real esvazia as sete obstruções. -/
theorem sem_obstrucoes_de_final_root {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} {c f pr e : Prop}
    (r : ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :
    SemObstrucoes H Y :=
  have L := ATK.FinalRootSpec.lacunas_de_final_root_real r
  (alvo_iff_sem_obstrucoes L.modularidade).mp (closedMath_real L)

theorem refutacao_esvazia {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}} {c f pr e : Prop}
    (h : ¬ SemObstrucoes H Y) :
    IsEmpty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  ⟨fun r => h (sem_obstrucoes_de_final_root r)⟩

variable {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}} {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
  {c f pr e : Prop}

theorem zero_fora_esvazia (z : ATK.ForaDaLinha.ZeroFora) :
    IsEmpty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  refutacao_esvazia fun h => h.1.1.false z

theorem beal_esvazia {a b c' x y z : ℕ} (o : ATK.Obstrucoes.ObstrucaoBeal a b c' x y z) :
    IsEmpty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  refutacao_esvazia fun h => h.1.2.1 a b c' x y z o

theorem ns_esvazia (o : ObstrucaoNS) :
    IsEmpty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  refutacao_esvazia fun h => h.1.2.2.1 o

theorem pnp_esvazia (o : ObstrucaoPNP) :
    IsEmpty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  refutacao_esvazia fun h => h.1.2.2.2.1 o

theorem bsd_esvazia (o : ATK.Obstrucoes.ObstrucaoBSD ATK.BSDRefinada.modeloCompleto) :
    IsEmpty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  refutacao_esvazia fun h => h.1.2.2.2.2 o

theorem hodge_esvazia (o : ATK.Obstrucoes.ObstrucaoHodge H) :
    IsEmpty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  refutacao_esvazia fun h => h.2.1 o

theorem ym_esvazia (o : ATK.Obstrucoes.ObstrucaoYM Y) :
    IsEmpty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  refutacao_esvazia fun h => h.2.2 o

end ATK.CadeiaCompleta

#print axioms ATK.CadeiaCompleta.lacunas_iff
#print axioms ATK.CadeiaCompleta.final_root_real_iff
#print axioms ATK.CadeiaCompleta.ns_iff_sem_obstrucao
#print axioms ATK.CadeiaCompleta.explosao_de_obstrucao
#print axioms ATK.CadeiaCompleta.pnp_iff_sem_obstrucao
#print axioms ATK.CadeiaCompleta.bsd_iff_sem_obstrucao
#print axioms ATK.CadeiaCompleta.alvo_iff_sem_obstrucoes
#print axioms ATK.CadeiaCompleta.final_root_iff_sem_obstrucoes
#print axioms ATK.CadeiaCompleta.sem_obstrucoes_de_final_root
#print axioms ATK.CadeiaCompleta.refutacao_esvazia
#print axioms ATK.CadeiaCompleta.zero_fora_esvazia
#print axioms ATK.CadeiaCompleta.beal_esvazia
#print axioms ATK.CadeiaCompleta.ns_esvazia
#print axioms ATK.CadeiaCompleta.pnp_esvazia
#print axioms ATK.CadeiaCompleta.bsd_esvazia
#print axioms ATK.CadeiaCompleta.hodge_esvazia
#print axioms ATK.CadeiaCompleta.ym_esvazia

namespace ATK.CadeiaCompleta

/-- Exact obstruction indicator, not an independent proof of emptiness. -/
noncomputable def obstructionBoundary (P : Prop) : ℝ≥0∞ := by
  classical
  exact if P then ⊤ else 0

theorem obstructionBoundary_zero (P : Prop) :
    obstructionBoundary P = 0 ↔ ¬ P := by
  classical
  by_cases h : P <;> simp [obstructionBoundary, h]

theorem obstructionBoundary_top (P : Prop) :
    obstructionBoundary P = ⊤ ↔ P := by
  classical
  by_cases h : P <;> simp [obstructionBoundary, h]

theorem obstructionBoundary_bounds (P : Prop) :
    0 ≤ obstructionBoundary P ∧ obstructionBoundary P ≤ ⊤ :=
  ⟨bot_le, le_top⟩

theorem final_root_iff_exact_boundary
    {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    (c f pr e : Prop) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) ↔
      c ∧ f ∧ pr ∧ e ∧ Pontes H Y ∧
        obstructionBoundary (¬ SemObstrucoes H Y) = 0 := by
  classical
  rw [obstructionBoundary_zero, not_not]
  exact final_root_iff_sem_obstrucoes hE hC c f pr e

theorem exact_boundary_refutes
    {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    {c f pr e : Prop}
    (h : obstructionBoundary (¬ SemObstrucoes H Y) = ⊤) :
    IsEmpty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  refutacao_esvazia ((obstructionBoundary_top _).mp h)

end ATK.CadeiaCompleta

#print axioms ATK.CadeiaCompleta.final_root_iff_exact_boundary
#print axioms ATK.CadeiaCompleta.exact_boundary_refutes

namespace ATK.CadeiaCompleta
open ATK.ClosedMathReal

/-- The full BSD residual already carries refined O7 and hence analytic
continuation. This is not an independent unconditional modularity proof. -/
theorem modularidade_de_sem_obstrucoes
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (w : SemObstrucoes H Y) : ATK.LigacaoBSD.Modularidade := by
  have hFull := (ATK.Obstrucoes.bsd_iff_sem_obstrucao ATK.BSDRefinada.modeloCompleto).mpr
    w.1.2.2.2.2
  exact ATK.BSDContinuationBound.modularidade_of_refined hFull.2

/-- Full refined BSD already implies the exact continuation required by
the fidelity bridge, even in the reverse direction. -/
theorem modularidade_de_alvo
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (h : ClosedMathRealAlvo H Y) : ATK.LigacaoBSD.Modularidade :=
  ATK.BSDContinuationBound.modularidade_of_refined
    (ATK.BSDRefinada.refinedOpen_iff.mpr h.1.2.2.2.2.2)

/-- No extra bridge premise is needed to equate the full existing targets
to their full residual obstruction spaces. -/
theorem alvo_iff_sem_obstrucoes_proved_modularidade
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} :
    ClosedMathRealAlvo H Y ↔ SemObstrucoes H Y :=
  ⟨fun h => (alvo_iff_sem_obstrucoes (modularidade_de_alvo h)).mp h,
    fun w => (alvo_iff_sem_obstrucoes (modularidade_de_sem_obstrucoes w)).mpr w⟩

/-- The BSD low rank and Hodge known-case bridges are projections of the
full residual witnesses. YM reconstruction remains a separate input for
the original, stronger FINAL_ROOT specification. -/
theorem pontes_de_sem_obstrucoes
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (hYM : ATK.Termos.YM.ponteB7 Y) (w : SemObstrucoes H Y) : Pontes H Y := by
  have hFull := (ATK.Obstrucoes.bsd_iff_sem_obstrucao ATK.BSDRefinada.modeloCompleto).mpr
    w.1.2.2.2.2
  have hHodge := (ATK.Obstrucoes.hodge_iff_sem_obstrucao H).mpr w.2.1
  exact ⟨modularidade_de_sem_obstrucoes w,
    ((ATK.Termos.BSD.decomposicao ATK.BSDRefinada.modeloCompleto).mp hFull).1,
    ((ATK.Termos.Hodge.decomposicao H).mp hHodge).1, hYM⟩

/-- Exact original FINAL_ROOT: four bridge fields reduced to one independent
bridge input when the full residuals are already supplied. No leaf producer
is assumed proven, and both genuine converse hypotheses remain visible. -/
theorem final_root_iff_reduced_obstructions
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    (c f pr e : Prop) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) ↔
      c ∧ f ∧ pr ∧ e ∧ ATK.Termos.YM.ponteB7 Y ∧ SemObstrucoes H Y := by
  constructor
  · intro h
    obtain ⟨hc,hf,hpr,he,p,w⟩ := (final_root_iff_sem_obstrucoes hE hC c f pr e).mp h
    exact ⟨hc,hf,hpr,he,p.ymB7,w⟩
  · rintro ⟨hc,hf,hpr,he,hYM,w⟩
    exact (final_root_iff_sem_obstrucoes hE hC c f pr e).mpr
      ⟨hc,hf,hpr,he,pontes_de_sem_obstrucoes hYM w,w⟩

end ATK.CadeiaCompleta

#print axioms ATK.CadeiaCompleta.modularidade_de_sem_obstrucoes
#print axioms ATK.CadeiaCompleta.modularidade_de_alvo
#print axioms ATK.CadeiaCompleta.alvo_iff_sem_obstrucoes_proved_modularidade
#print axioms ATK.CadeiaCompleta.pontes_de_sem_obstrucoes
#print axioms ATK.CadeiaCompleta.final_root_iff_reduced_obstructions
