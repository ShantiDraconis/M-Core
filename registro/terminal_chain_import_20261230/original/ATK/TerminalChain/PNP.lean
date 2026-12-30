import ATK.Oraculo.Folhas20261229

namespace ATK.TerminalChain
open ATK.Termos

-- Exact target, not a proof or a new axiom.
abbrev TargetPNP : Prop := PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT

end ATK.TerminalChain
