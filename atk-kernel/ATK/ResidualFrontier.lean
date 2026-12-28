import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ATK — fronteira residual: cobertura, eliminação, energia positiva, Schur e testemunhas

Rotas até teorias já fechadas (Mathlib e módulos ATK auditados): `ATK.ResidualFrontierRotas`.
Aplicação na linha RH (menores de Toeplitz dos coeficientes de `Ξ`): `ATK.ResidualFrontierRH`.

`TerminalWitness P` é habitado para toda `P` com `Classical.choice`
(`ATK.ResidualFrontierRotas.terminalWitness_nonempty`): um termo desse tipo não certifica nada.
-/

namespace ATK.ResidualFrontier

theorem coverage_exact {A B P : Prop} (pos : A → P) (neg : B → ¬ P)
    (cover : A ∨ B) : (A ↔ P) ∧ (B ↔ ¬ P) := by
  constructor
  · refine ⟨pos, ?_⟩
    intro hp
    rcases cover with ha | hb
    · exact ha
    · exact False.elim (neg hb hp)
  · refine ⟨neg, ?_⟩
    intro hn
    rcases cover with ha | hb
    · exact False.elim (hn (pos ha))
    · exact hb

theorem eliminate_negative {A B P : Prop} (pos : A → P)
    (cover : A ∨ B) (hn : ¬ B) : P :=
  cover.elim pos (fun hb => False.elim (hn hb))

theorem eliminate_positive {A B P : Prop} (neg : B → ¬ P)
    (cover : A ∨ B) (hn : ¬ A) : ¬ P :=
  cover.elim (fun ha => False.elim (hn ha)) neg

theorem coverage_not_enough :
    ∃ A B P : Prop, (A → P) ∧ (B → ¬ P) ∧ (A ∨ B) ∧ ¬ P := by
  exact ⟨False, True, False, id, fun _ h => h, Or.inr trivial, id⟩

theorem two_energy_zero (x y a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : 0 < b) :
    a*x+b*y=0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    have hax : 0 ≤ a*x := mul_nonneg ha.le hx
    have hby : 0 ≤ b*y := mul_nonneg hb.le hy
    have h1 : a*x=0 := by linarith
    have h2 : b*y=0 := by linarith
    exact ⟨(mul_eq_zero.mp h1).resolve_left (ne_of_gt ha),
      (mul_eq_zero.mp h2).resolve_left (ne_of_gt hb)⟩
  · rintro ⟨rfl,rfl⟩
    ring

theorem schur_step (d r s : ℝ) (hs : 0 < s) (h : r^2 ≤ s*d) :
    0 ≤ d-r^2/s ∧ d-r^2/s ≤ d := by
  constructor
  · have hh : r^2/s ≤ d := (div_le_iff₀ hs).2 (by linarith [mul_comm s d])
    linarith
  · have hh : 0 ≤ r^2/s := div_nonneg (sq_nonneg r) hs.le
    linarith

def TerminalWitness (P : Prop) : Type := PSum P (¬ P)

def transfer {P Q : Prop} (h : P ↔ Q) :
    TerminalWitness P → TerminalWitness Q
  | .inl p => .inl (h.mp p)
  | .inr np => .inr (fun q => np (h.mpr q))

def terminalFamily {ι : Type} (P : ι → Prop) : Type :=
  (i : ι) → TerminalWitness (P i)

example : TerminalWitness True := .inl trivial
example : TerminalWitness False := .inr id
example : ¬ (True ∧ False) := fun h => h.2

end ATK.ResidualFrontier

#print axioms ATK.ResidualFrontier.coverage_exact
#print axioms ATK.ResidualFrontier.eliminate_negative
#print axioms ATK.ResidualFrontier.eliminate_positive
#print axioms ATK.ResidualFrontier.coverage_not_enough
#print axioms ATK.ResidualFrontier.two_energy_zero
#print axioms ATK.ResidualFrontier.schur_step
#print axioms ATK.ResidualFrontier.transfer
