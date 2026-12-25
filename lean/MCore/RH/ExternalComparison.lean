import Mathlib

namespace MCore.RH.ExternalComparison

/-- Abstract finite comparison: a frequent obstruction cannot coexist
with an eventual upper cap and arbitrarily large eventual admissible gains.
This is the logical mechanism extracted from OpenAI's critical_line_of_comparison,
not a proof of the arithmetic inputs. -/
theorem exclude_obstruction {α : Type*} (F : Filter α)
    (obstruction : α → Prop) (admissible : α → ℝ → Prop)
    (frequent : ∃ᶠ x in F, obstruction x)
    (cap : ∃ B : ℝ, ∀ᶠ x in F, obstruction x →
      ∀ g : ℝ, admissible x g → g ≤ B)
    (unbounded : ∀ R : ℝ, ∀ᶠ x in F, ∃ g : ℝ, admissible x g ∧ R ≤ g) :
    False := by
  obtain ⟨B, hB⟩ := cap
  have h : ∀ᶠ x in F, ¬ obstruction x := by
    filter_upwards [hB, unbounded (B + 1)] with x hx hy
    intro ho
    obtain ⟨g, hg, hge⟩ := hy
    have hle := hx ho g hg
    linarith
  exact frequent h

#print axioms MCore.RH.ExternalComparison.exclude_obstruction

end MCore.RH.ExternalComparison
