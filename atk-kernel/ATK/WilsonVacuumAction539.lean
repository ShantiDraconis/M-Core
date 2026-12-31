import ATK.SpecialUnitaryWilsonProducer

/-! The historical route "positive classical lattice action on every
connection" is incompatible with the actual Wilson SU(N) vacuum. This
does not refute the mass gap of the quantum Hamiltonian. The scalar
normalization and exact vacuum action shift remain explicit. -/
set_option autoImplicit false
open ATK.BaseRedeCalibre ATK.SpecialUnitaryWilsonProducer
namespace ATK.WilsonVacuumAction539

variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]

def vacuumLinks : Elos d L (SU N) := fun _ _ => 1

theorem plaqueta_vacuum (x : Sitio d L) (i j : Fin d) :
    plaqueta (vacuumLinks (d:=d) (L:=L) (N:=N)) x i j=1 := by
  simp [plaqueta,vacuumLinks]

theorem suTrace_one : suTrace (1:SU N) = (Fintype.card N:ℝ) := by
  unfold suTrace toUnitary reTr
  change (Matrix.trace (1:Matrix N N ℂ)).re=_
  simp

/-- Physical normalized plaquette trace, preserving the exact scalar normalization. -/
noncomputable def normalizedSUTrace (A : SU N) : ℝ :=
  suTrace A/(Fintype.card N:ℝ)

theorem normalizedSUTrace_one [Nonempty N] : normalizedSUTrace (1:SU N)=1 := by
  have hN : 0<(Fintype.card N:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold normalizedSUTrace
  rw [suTrace_one,div_self hN.ne']

theorem normalizedSUTrace_class : Classe (normalizedSUTrace (N:=N)) := by
  intro g h
  unfold normalizedSUTrace
  rw [suTrace_class]

/-- Normalized classical Wilson action of the actual all-identity link
configuration is exact zero, not the spectral gap or an asymptotic zero. -/
theorem normalized_vacuum_action [Nonempty N] :
    wilson (normalizedSUTrace (N:=N)) (vacuumLinks (d:=d) (L:=L) (N:=N))=0 := by
  unfold wilson
  simp [plaqueta_vacuum,normalizedSUTrace_one]

theorem normalized_pure_gauge_action [Nonempty N] (g : Calibre d L (SU N)) :
    wilson (normalizedSUTrace (N:=N)) (acao g (vacuumLinks (d:=d) (L:=L) (N:=N)))=0 := by
  rw [wilson_invariante normalizedSUTrace_class,normalized_vacuum_action]

/-- Exact relation to the native previously used unnormalized trace:
the additive shift is retained rather than called a positive mass. -/
theorem raw_vacuum_action :
    wilson (suTrace (N:=N)) (vacuumLinks (d:=d) (L:=L) (N:=N)) =
      (L:ℝ)^d*(d:ℝ)^2*(1-(Fintype.card N:ℝ)) := by
  unfold wilson
  simp [plaqueta_vacuum,suTrace_one,Sitio,Fintype.card_fun,pow_two] <;> ring

theorem raw_action_nonpositive_at_vacuum [Nonempty N] :
    wilson (suTrace (N:=N)) (vacuumLinks (d:=d) (L:=L) (N:=N))≤0 := by
  rw [raw_vacuum_action]
  have hN : (1:ℝ)≤(Fintype.card N:ℝ) := by
    have h : 1≤Fintype.card N := Fintype.card_pos
    exact_mod_cast h
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hN)

/-- All actual normalized Wilson actions are nonnegative. Together
with the attained vacuum this determines their exact minimum. -/
theorem normalized_action_nonneg [Nonempty N] (U : Elos d L (SU N)) :
    0≤wilson (normalizedSUTrace (N:=N)) U := by
  have hN : 0<(Fintype.card N:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold wilson
  refine Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_)))
  apply sub_nonneg.mpr
  unfold normalizedSUTrace
  apply (div_le_iff₀ hN).mpr
  rw [one_mul]
  exact (le_abs_self _).trans (suTrace_abs _)

theorem normalized_action_exact_min [Nonempty N] :
    IsLeast {r:ℝ | ∃ U : Elos d L (SU N), r=wilson (normalizedSUTrace (N:=N)) U} 0 := by
  refine ⟨⟨vacuumLinks,(normalized_vacuum_action (d:=d) (L:=L) (N:=N)).symm⟩,?_⟩
  rintro r ⟨U,rfl⟩
  exact normalized_action_nonneg U

theorem no_uniform_positive_normalized_action [Nonempty N] :
    ¬ ∃ Δ>0, ∀ U : Elos d L (SU N), wilson (normalizedSUTrace (N:=N)) U≥Δ := by
  rintro ⟨Δ,hΔ,hall⟩
  have h := hall (vacuumLinks (d:=d) (L:=L) (N:=N))
  rw [normalized_vacuum_action] at h
  exact (not_lt_of_ge h) hΔ

/-- Even if the historical opaque lattice action is supplied a genuine
normalized Wilson identification, its antecedent fails. The original
mass-gap endpoint itself was axiomatized/placeholder, not replayed. -/
theorem no_uniform_positive_action_under_identification [Nonempty N]
    (A : Elos d L (SU N)→ℝ)
    (hid : ∀ U, A U = wilson (normalizedSUTrace (N:=N)) U) :
    ¬ ∃ Δ>0, ∀ U, A U≥Δ := by
  rintro ⟨Δ,hΔ,hall⟩
  exact no_uniform_positive_normalized_action (d:=d) (L:=L) (N:=N)
    ⟨Δ,hΔ,fun U => by rw [←hid U];exact hall U⟩

#print axioms plaqueta_vacuum
#print axioms suTrace_one
#print axioms normalized_vacuum_action
#print axioms normalized_pure_gauge_action
#print axioms raw_vacuum_action
#print axioms raw_action_nonpositive_at_vacuum
#print axioms normalized_action_nonneg
#print axioms normalized_action_exact_min
#print axioms no_uniform_positive_normalized_action
#print axioms no_uniform_positive_action_under_identification
end ATK.WilsonVacuumAction539
