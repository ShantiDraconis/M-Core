import ClayBSD.Statement

/-!
# Auditoria de axiomas

Cada `#guard_msgs` fixa a saída de `#print axioms`. Se aparecer qualquer axioma diferente
(inclusive `sorryAx`), a compilação falha.

`Classical.choice`, quando aparece, vem do Mathlib: `#print axioms Real` já dá
`[propext, Classical.choice, Quot.sound]` (idem `ℂ`, `Polynomial ℕ`, `Turing.TM2`).
-/

/-- info: 'ClayBSD.Conjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ClayBSD.Conjecture

/-- info: 'ClayBSD.continuation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ClayBSD.continuation_unique
