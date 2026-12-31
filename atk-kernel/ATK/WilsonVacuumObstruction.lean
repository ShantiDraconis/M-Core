import ATK.WilsonSiteComplex

namespace ATK.WilsonVacuumObstruction
open ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]

def vacuum : Elos d L (SU N) := fun _ _ => 1

theorem vacuum_plaquette (x : Sitio d L) (i j : Fin d) :
    plaqueta (vacuum (N := N)) x i j = 1 := by
  simp [plaqueta,vacuum]

theorem suTrace_one : suTrace (1 : SU N) = (Fintype.card N : ℝ) := by
  unfold suTrace toUnitary reTr
  change (Matrix.trace (1 : Matrix N N ℂ)).re = _
  simp

theorem vacuum_action : wilson suTrace (vacuum (d := d) (L := L) (N := N)) =
    ((L : ℝ)^d * (d : ℝ)^2) * (1 - (Fintype.card N : ℝ)) := by
  unfold wilson
  simp [vacuum_plaquette, suTrace_one, Sitio, Fintype.card_fun, pow_two]
  ring

theorem no_positive_uniform_action [Nonempty N] :
    ¬ ∃ Δ : ℝ, 0 < Δ ∧ ∀ U : Elos d L (SU N), Δ ≤ wilson suTrace U := by
  rintro ⟨Δ,hΔ,h⟩
  have hv := h vacuum
  rw [vacuum_action] at hv
  have hcard : (1 : ℝ) ≤ Fintype.card N := by
    exact_mod_cast Fintype.card_pos (α := N)
  have hn : ((L : ℝ)^d * (d : ℝ)^2) * (1 - (Fintype.card N : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hcard)
  linarith

/-- Physically normalized action: subtract the vacuum action. Its vacuum
is exactly zero. A uniform strictly positive classical-action lower bound
over all connections is not the quantum spectral mass gap. -/
noncomputable def vacuumSubtractedAction (U : Elos d L (SU N)) : ℝ :=
  wilson suTrace U - wilson suTrace (vacuum (d := d) (L := L) (N := N))

theorem vacuum_subtracted_zero :
    vacuumSubtractedAction (vacuum (d := d) (L := L) (N := N)) = 0 := by
  simp [vacuumSubtractedAction]

theorem no_positive_uniform_vacuumSubtractedAction :
    ¬ ∃ Δ : ℝ, 0 < Δ ∧ ∀ U : Elos d L (SU N), Δ ≤ vacuumSubtractedAction U := by
  rintro ⟨Δ,hΔ,h⟩
  have hz := h vacuum
  rw [vacuum_subtracted_zero] at hz
  linarith

#print axioms vacuum_plaquette
#print axioms suTrace_one
#print axioms vacuum_action
#print axioms no_positive_uniform_action
#print axioms vacuum_subtracted_zero
#print axioms no_positive_uniform_vacuumSubtractedAction
end ATK.WilsonVacuumObstruction
