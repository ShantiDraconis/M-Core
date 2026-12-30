import ATK.Oraculo.Folhas20261229

namespace ATK.TerminalChain
open ATK.Termos

-- Exact target, not a proof or a new axiom.
abbrev TargetHodgeB5 (H : ATK.Conditional.Hodge.HodgeModel.{0, 0}) : Prop := Hodge.ponteB5 H

end ATK.TerminalChain
