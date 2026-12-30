import NavierStokes.ComparatorR3Theorem
import ATK.NSBridge

/-!
# ATK — Alternativa (C) do Clay para Navier–Stokes, no pino 4.35

`NavierStokes.ComparatorBridge.navier_stokes_breakdown_R3` vem do porte para Lean 4.35 /
Mathlib 56a0058 da formalização Apache-2.0 `openai/NavierStokesAndEuler` (commit f9e8bc5),
em `atk-kernel/NavierStokes/` (origem e mudanças em `NavierStokes/PROVENANCE.json`).
O seu tipo é exatamente `ATK.NSBridge.FCBreakdownR3`, e a ponte já certificada
`ATK.NSBridge.clayC_of_fc` leva-o ao enunciado `ATK.Exact.ClayC`.

Isto é a alternativa (C): explosão em ℝ³ com dado inicial suave e força suave com decaimento.
Não é a folha (A) de regularidade global sem força (`ATK.ClosedMathReal.NSReal`), que continua
aberta.
-/

namespace ATK.NSFechamentoC

/-- O teorema portado tem exatamente o tipo `FCBreakdownR3`. -/
theorem fcBreakdownR3 : ATK.NSBridge.FCBreakdownR3 :=
  fun ν hν => NavierStokes.ComparatorBridge.navier_stokes_breakdown_R3 ν hν

/-- Alternativa (C) do Clay, no enunciado do ATK. -/
theorem clayC : ATK.Exact.ClayC := ATK.NSBridge.clayC_of_fc fcBreakdownR3

/-- O enunciado oficial do problema (A ∨ B ∨ C ∨ D), por (C). -/
theorem navierStokes : ATK.Exact.NavierStokes := ATK.NSBridge.navierStokes_of_fc fcBreakdownR3

end ATK.NSFechamentoC

#print axioms ATK.NSFechamentoC.fcBreakdownR3
#print axioms ATK.NSFechamentoC.clayC
#print axioms ATK.NSFechamentoC.navierStokes
