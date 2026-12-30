import ATK.TerminalChain.Assembly
namespace ATK.TerminalChain
theorem terminal {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (h : ATK.Oraculo.FolhasAbertas H Y) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  (ATK.Oraculo.final_root_iff_folhas H Y c f pr e).2 ⟨hc,hf,hp,he,h⟩
#print axioms terminal
end ATK.TerminalChain
