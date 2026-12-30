import ATK.Terminal.RH

example : _root_.RiemannHypothesis := ATK.Terminal.RH.terminal
example : Filter.Tendsto ATK.Conditional.Riemann.DN Filter.atTop (nhds 0) := ATK.Terminal.RH.produtorQ

#print axioms ATK.Terminal.RH.produtorQ
#print axioms ATK.Terminal.RH.terminal
#print axioms ATK.NecessidadeRH.rh_iff_DN
#print axioms _root_.riemannHypothesis
