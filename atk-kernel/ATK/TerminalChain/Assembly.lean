import ATK.TerminalChain.RH
import ATK.TerminalChain.Beal
import ATK.TerminalChain.NS
import ATK.TerminalChain.PNP
import ATK.TerminalChain.BSDB6
import ATK.TerminalChain.BSDO6
import ATK.TerminalChain.BSDO7
import ATK.TerminalChain.HodgeB5
import ATK.TerminalChain.HodgeO5
import ATK.TerminalChain.YMB7
import ATK.TerminalChain.YMO8

namespace ATK.TerminalChain
open ATK.Termos
theorem assemble {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (rh : TargetRH) (beal : TargetBeal) (ns : TargetNS) (pnp : TargetPNP)
    (b6 : TargetBSDB6) (o6 : TargetBSDO6) (o7 : TargetBSDO7)
    (h5 : TargetHodgeB5 H) (ho5 : TargetHodgeO5 H)
    (y7 : TargetYMB7 Y) (yo8 : TargetYMO8 Y) : ATK.Oraculo.FolhasAbertas H Y :=
  ⟨ATK.Oraculo.rh_iff_native_compression.mp rh,
    ATK.Oraculo.beal_iff_exact_even_lift.mp beal,
    ATK.Oraculo.ns_iff_minimal_angular_residual.mp ns,
    ATK.Oraculo.pnp_iff_native_length_record.mp pnp,
    b6, o6, ATK.Oraculo.bsd_refined_iff_real_crossProduct.mp o7, h5, ho5, y7, yo8⟩

end ATK.TerminalChain
