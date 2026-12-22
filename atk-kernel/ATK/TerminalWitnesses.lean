import ATK.CadeiaCompleta

/-! Terminal witness interface. No existence claim is made. -/
namespace ATK.TerminalWitnesses

open ATK.CadeiaCompleta

structure Witnesses (H : ATK.Conditional.Hodge.HodgeModel.{0, 0})
    (Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}) : Prop where
  rh : IsEmpty ATK.ForaDaLinha.ZeroFora
  beal : ∀ a b c x y z, ¬ ATK.Obstrucoes.ObstrucaoBeal a b c x y z
  ns : ¬ ObstrucaoNS
  pnp : ¬ ObstrucaoPNP
  bsd : ¬ ATK.Obstrucoes.ObstrucaoBSD ATK.BSDRefinada.modeloCompleto
  hodge : ¬ ATK.Obstrucoes.ObstrucaoHodge H
  ym : ¬ ATK.Obstrucoes.ObstrucaoYM Y

theorem assemble {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (w : Witnesses H Y) : SemObstrucoes H Y :=
  ⟨⟨w.rh, w.beal, w.ns, w.pnp, w.bsd⟩, w.hodge, w.ym⟩

theorem terminal {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (hE : ATK.PonteNS.EnstrofiaGlobal) (hC : ATK.ResiduoYM.OSConverse Y)
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (p : Pontes H Y) (w : Witnesses H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  (final_root_iff_sem_obstrucoes hE hC c f pr e).mpr
    ⟨hc, hf, hp, he, p, assemble w⟩

end ATK.TerminalWitnesses

#print axioms ATK.TerminalWitnesses.assemble
#print axioms ATK.TerminalWitnesses.terminal
