import NavierStokes.ComparatorR3Theorem
import ATK.NSBridge

/-- O tipo do teorema portado é exatamente `ATK.NSBridge.FCBreakdownR3`. -/
theorem nsFinal_fcBreakdownR3 : ATK.NSBridge.FCBreakdownR3 :=
  fun ν hν => NavierStokes.ComparatorBridge.navier_stokes_breakdown_R3 ν hν

/-- Alternativa (C) do Clay no enunciado do ATK. -/
theorem nsFinal_clayC : ATK.Exact.ClayC := ATK.NSBridge.clayC_of_fc nsFinal_fcBreakdownR3

theorem nsFinal_navierStokes : ATK.Exact.NavierStokes := ATK.NSBridge.navierStokes_of_fc nsFinal_fcBreakdownR3

#print axioms NavierStokes.ComparatorBridge.navier_stokes_breakdown_R3
#print axioms nsFinal_fcBreakdownR3
#print axioms nsFinal_clayC
#print axioms nsFinal_navierStokes
