import ATK.ClosedMathReal
import ATK.FinalRootSpec
import ATK.BaezDuarteBridge
import ATK.AccumulatedTolerance
import ATK.OrientedZero
import Mathlib.Data.EReal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace ATK.ClosedMathReal
open ATK.Termos ATK.Conditional.Riemann ATK.RiemannConcrete
open Set Filter

/-- Exact cardinal, including infinity: unlike Nat.card, no infinite type
    collapses to zero. This is an adapter, not a replacement terminal. -/
theorem enat_card_le_zero_iff (X : Type*) :
    ENat.card X ≤ 0 ↔ IsEmpty X := by
  rw [le_zero_iff,ENat.card_eq_zero_iff_empty]

noncomputable def rhResidual : ℝ := ⨅ n, DN n
theorem rhResidual_nonneg : 0 ≤ rhResidual := le_ciInf DN_nonneg
theorem rh_from_inclusive (h : ATK.OrientedZero.QualifiedZero .variational rhResidual) : RH.produtorQ :=
  RH.produtor_iff_empty.mpr
    (ATK.ForaDaLinha.riemann_iff_vazio.mp (ATK.BaezDuarteBridge.riemann_of_iInf_zero h.vanishes))

/-- Reuse the canonical original primitive witness; no parallel cardinal. -/
noncomputable abbrev bealResidual : ENat := ENat.card ATK.Conditional.Beal.PrimitiveSextuple
theorem bealResidual_iff : ATK.OrientedZero.QualifiedZero .diofantine bealResidual ↔ Beal.produtor :=
  ATK.Conditional.Beal.beal_iff_classical.trans Beal.exato.symm

/-- Reuse the migrated canonical NS supremum, not an auxiliary copy. -/
noncomputable abbrev nsResidual (M : ATK.Conditional.NavierStokes.NSModel.{0})
    (u : M.Data) (T : ℝ) : EReal := ATK.Conditional.NavierStokes.enstrophySup M u T

theorem nsResidual_nonneg (M : ATK.Conditional.NavierStokes.NSModel.{0})
    (u : M.Data) (T : ℝ) : 0 ≤ nsResidual M u T :=
  ATK.Conditional.NavierStokes.enstrophySup_nonneg M u T

theorem nsResidual_finite_iff (M : ATK.Conditional.NavierStokes.NSModel.{0})
    (u : M.Data) (T : ℝ) :
    nsResidual M u T < ⊤ ↔ ∃ B : ℝ, ∀ t ∈ Ico 0 T, M.enstrophy u t ≤ B :=
  ATK.Conditional.NavierStokes.enstrophySup_finite_iff M u T

theorem ns_from_inclusive
    (h : ∀ u, ATK.LigacaoNS.modeloNS.Admissible u → ∀ T : ℝ, 0<T →
      ATK.LigacaoNS.modeloNS.SmoothOn u T → nsResidual ATK.LigacaoNS.modeloNS u T < ⊤) :
    NS.produtorO3 ATK.LigacaoNS.modeloNS := by
  intro u hu T ht hs
  exact (nsResidual_finite_iff _ u T).mp (h u hu T ht hs)

/-- Reuse actual SAT, FinTM2, and cumulative tolerance; no finite-scale substitute. -/
theorem pnp_from_inclusive
    (h : ∀ χ : ATK.LigacaoPNP.Palavra → Bool,
      (∀ w, w∈ATK.ModeloPNP.SAT ↔ χ w=true) →
      ∀ A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool χ,
      Tendsto (MCore.Accumulated.budget (MCore.Accumulated.envelope (MCore.Accumulated.trace A))) atTop atTop) :
    PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT :=
  (not_congr (ATK.LigacaoPNP.emPClassical_iff _)).mpr
    ((MCore.Accumulated.native_not_EmP_iff_divergent_compression ATK.ModeloPNP.SAT).mpr h)

/-- The exact cardinal is now the original definition of the middle obligation. -/
noncomputable abbrev hodgeResidual (H : ATK.Conditional.Hodge.HodgeModel.{0,0}) : ENat :=
  ATK.Conditional.Hodge.middleDefect H
theorem hodgeResidual_iff (H : ATK.Conditional.Hodge.HodgeModel.{0,0}) :
    ATK.OrientedZero.QualifiedZero .algebraicCycle (hodgeResidual H) ↔ Hodge.produtorO5 H :=
  ATK.Conditional.Hodge.middleClassical_iff H

noncomputable def rankResidual (M : ATK.Conditional.BSD.BSDModel.{0}) (E : M.Curve) : ℤ :=
  (M.rank E : ℤ)-(M.analyticRank E : ℤ)
theorem rankResidual_qualified_iff (M : ATK.Conditional.BSD.BSDModel.{0}) (E : M.Curve) :
    ATK.OrientedZero.QualifiedZero .arithmeticRank (rankResidual M E) ↔
      M.rank E = M.analyticRank E := by
  simp [ATK.OrientedZero.qualified_iff,rankResidual,sub_eq_zero]
theorem bsd_rank_from_inclusive
    (h : ∀ E, 2≤ATK.BSDRefinada.modeloCompleto.analyticRank E →
       ATK.OrientedZero.QualifiedZero .arithmeticRank (rankResidual ATK.BSDRefinada.modeloCompleto E)) :
    BSD.produtorO6 ATK.BSDRefinada.modeloCompleto := by
  intro E hE
  exact (rankResidual_qualified_iff _ E).mp (h E hE)

/-- Existing adapter name, now an alias of the canonical model-level margin. -/
noncomputable abbrev ymMargin (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) (G : Y.Group) : EReal :=
  ATK.Conditional.YangMills.clusterRateMargin Y G
theorem ymMargin_nonneg (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) (G : Y.Group) :
    0 ≤ ymMargin Y G := ATK.Conditional.YangMills.admissibleMargin_nonneg _
theorem ymMargin_pos_iff (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) (G : Y.Group) :
    0 < ymMargin Y G ↔ ∃ μ, Y.OSAxioms G μ ∧ ∃ m : ℝ, 0 < m ∧ Y.ClusterRate μ m :=
  ATK.Conditional.YangMills.clusterRateMargin_pos_iff Y G

/-- Direct application to the original consumer and the original target,
    not a separate FINAL_ROOT. All complementary bounds are explicit. -/
theorem lacunas_from_inclusive
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}} {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (rh : ATK.OrientedZero.QualifiedZero .variational rhResidual) (beal : ATK.OrientedZero.QualifiedZero .diofantine bealResidual)
    (ns : ∀ u, ATK.LigacaoNS.modeloNS.Admissible u → ∀ T : ℝ, 0<T →
      ATK.LigacaoNS.modeloNS.SmoothOn u T → nsResidual ATK.LigacaoNS.modeloNS u T < ⊤)
    (pnp : ∀ χ : ATK.LigacaoPNP.Palavra → Bool,
      (∀ w, w∈ATK.ModeloPNP.SAT ↔ χ w=true) →
      ∀ A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool χ,
      Tendsto (MCore.Accumulated.budget (MCore.Accumulated.envelope (MCore.Accumulated.trace A))) atTop atTop)
    (modularidade : ATK.LigacaoBSD.Modularidade)
    (bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto)
    (bsd : ∀ E, 2≤ATK.BSDRefinada.modeloCompleto.analyticRank E →
      ATK.OrientedZero.QualifiedZero .arithmeticRank (rankResidual ATK.BSDRefinada.modeloCompleto E))
    (bsdO7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto)
    (hodgeB5 : Hodge.ponteB5 H) (hodge : ATK.OrientedZero.QualifiedZero .algebraicCycle (hodgeResidual H))
    (ymB7 : YM.ponteB7 Y) (ym : ∀ G, Y.CompactSimple G → 0<ymMargin Y G) :
    LacunasQ H Y :=
  ⟨rh_from_inclusive rh,(bealResidual_iff).mp beal,ns_from_inclusive ns,
    pnp_from_inclusive pnp,modularidade,bsdB6,bsd_rank_from_inclusive bsd,
    bsdO7,hodgeB5,(hodgeResidual_iff H).mp hodge,ymB7,
    (ATK.Conditional.YangMills.constructiveYM4D_iff_classical Y).mp ym⟩

theorem closedMath_real_inclusive
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}} {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (rh : ATK.OrientedZero.QualifiedZero .variational rhResidual) (beal : ATK.OrientedZero.QualifiedZero .diofantine bealResidual)
    (ns : ∀ u, ATK.LigacaoNS.modeloNS.Admissible u → ∀ T : ℝ, 0<T →
      ATK.LigacaoNS.modeloNS.SmoothOn u T → nsResidual ATK.LigacaoNS.modeloNS u T < ⊤)
    (pnp : ∀ χ : ATK.LigacaoPNP.Palavra → Bool,
      (∀ w, w∈ATK.ModeloPNP.SAT ↔ χ w=true) →
      ∀ A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool χ,
      Tendsto (MCore.Accumulated.budget (MCore.Accumulated.envelope (MCore.Accumulated.trace A))) atTop atTop)
    (modularidade : ATK.LigacaoBSD.Modularidade)
    (bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto)
    (bsd : ∀ E, 2≤ATK.BSDRefinada.modeloCompleto.analyticRank E →
      ATK.OrientedZero.QualifiedZero .arithmeticRank (rankResidual ATK.BSDRefinada.modeloCompleto E))
    (bsdO7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto)
    (hodgeB5 : Hodge.ponteB5 H) (hodge : ATK.OrientedZero.QualifiedZero .algebraicCycle (hodgeResidual H))
    (ymB7 : YM.ponteB7 Y) (ym : ∀ G, Y.CompactSimple G → 0<ymMargin Y G) :
    ClosedMathRealAlvo H Y :=
  closedMath_real (lacunas_from_inclusive (H := H) (Y := Y) rh beal ns pnp modularidade bsdB6 bsd bsdO7 hodgeB5 hodge ymB7 ym).toLacunas

theorem final_root_real_from_inclusive
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}} {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (rh : ATK.OrientedZero.QualifiedZero .variational rhResidual) (beal : ATK.OrientedZero.QualifiedZero .diofantine bealResidual)
    (ns : ∀ u, ATK.LigacaoNS.modeloNS.Admissible u → ∀ T : ℝ, 0<T →
      ATK.LigacaoNS.modeloNS.SmoothOn u T → nsResidual ATK.LigacaoNS.modeloNS u T < ⊤)
    (pnp : ∀ χ : ATK.LigacaoPNP.Palavra → Bool,
      (∀ w, w∈ATK.ModeloPNP.SAT ↔ χ w=true) →
      ∀ A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool χ,
      Tendsto (MCore.Accumulated.budget (MCore.Accumulated.envelope (MCore.Accumulated.trace A))) atTop atTop)
    (modularidade : ATK.LigacaoBSD.Modularidade)
    (bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto)
    (bsd : ∀ E, 2≤ATK.BSDRefinada.modeloCompleto.analyticRank E →
      ATK.OrientedZero.QualifiedZero .arithmeticRank (rankResidual ATK.BSDRefinada.modeloCompleto E))
    (bsdO7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto)
    (hodgeB5 : Hodge.ponteB5 H) (hodge : ATK.OrientedZero.QualifiedZero .algebraicCycle (hodgeResidual H))
    (ymB7 : YM.ponteB7 Y) (ym : ∀ G, Y.CompactSimple G → 0<ymMargin Y G) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  (ATK.FinalRootSpec.final_root_real_nonempty_iff H Y c f pr e).mpr
    ⟨hc,hf,hp,he,(lacunas_from_inclusive (H := H) (Y := Y) rh beal ns pnp modularidade bsdB6 bsd bsdO7 hodgeB5 hodge ymB7 ym).toLacunas⟩

end ATK.ClosedMathReal
#print axioms ATK.ClosedMathReal.enat_card_le_zero_iff
#print axioms ATK.ClosedMathReal.rhResidual_nonneg
#print axioms ATK.ClosedMathReal.rh_from_inclusive
#print axioms ATK.ClosedMathReal.bealResidual_iff
#print axioms ATK.ClosedMathReal.nsResidual_nonneg
#print axioms ATK.ClosedMathReal.nsResidual_finite_iff
#print axioms ATK.ClosedMathReal.ns_from_inclusive
#print axioms ATK.ClosedMathReal.pnp_from_inclusive
#print axioms ATK.ClosedMathReal.hodgeResidual_iff
#print axioms ATK.ClosedMathReal.rankResidual_qualified_iff
#print axioms ATK.ClosedMathReal.bsd_rank_from_inclusive
#print axioms ATK.ClosedMathReal.ymMargin_nonneg
#print axioms ATK.ClosedMathReal.ymMargin_pos_iff
#print axioms ATK.ClosedMathReal.closedMath_real_inclusive

#print axioms ATK.ClosedMathReal.lacunas_from_inclusive
#print axioms ATK.ClosedMathReal.final_root_real_from_inclusive
