import ATK.NSEnergyIdentity44

open MeasureTheory Set Filter Topology
open scoped Real

namespace ATK.NSEnergyConsumer44

open ATK.LigacaoNS ATK.NSFourierBase ATK.NSPicard ATK.NSMild ATK.NSSuave ATK.NSTempo
  ATK.NSSimetria ATK.NSFisico ATK.NSDado ATK.NSEnergia ATK.NSEnergyIdentity44

/-- For every genuine real divergence-free Schwartz datum, construct the original mild
amplitude and supply both Hermitian and divergence-free hypotheses of the energy consumer.
The time interval is local, not a global regularity claim. -/
theorem smooth_local_energy (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3)
    (hdiv : ∀ x, div u₀ x = 0) :
    ∃ T > 0, ∃ a : ℝ → E3 → C3, BoaW a ∧
      (∀ t ∈ Icc 0 T, ∀ ξ, a t ξ = heat ν t ξ • ahat u₀ ξ -
        ∫ s in (0:ℝ)..t, duhI ν a a t s ξ) ∧
      (∀ t, Herm (a t)) ∧
      (∀ t ξ, inner ℂ (cpx ξ) (a t ξ) = 0) ∧
      (∀ s : ℝ, ∫ ξ, 2 * (inner ℂ (a s ξ) (ader ν a 1 s ξ)).re ≤ 0) ∧
      (∀ t ∈ Icc 0 T, ∫ ξ, ‖a t ξ‖^2 ≤ ∫ ξ, ‖ahat u₀ ξ‖^2) ∧
      (∀ t ∈ Icc 0 T, (∫ ξ, ‖a t ξ‖^2) - (∫ ξ, ‖ahat u₀ ξ‖^2) =
        ∫ s in (0:ℝ)..t, ∫ ξ, -2 * kappa ν ξ * ‖a s ξ‖^2) := by
  obtain ⟨M,hM⟩ := ahat_dado u₀
  obtain ⟨T,hT,a,ha4,hmild,hdivF,-,hbnd,hherm⟩ :=
    existe_branda_herm hν hM (ahat_div u₀ hdiv) (ahat_herm u₀)
  have haW : BoaW a := by
    refine ⟨ha4.cont, fun m => ?_⟩
    obtain ⟨C0,-,hC0⟩ := ahat_bound u₀ m
    obtain ⟨C,hC⟩ := hbnd m C0 hC0
    refine ⟨max C 0, le_max_right _ _, fun t ξ => (hC t ξ).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_pos.mpr (w_pos m ξ)).le
  have ha0 : a 0 = ahat u₀ := by
    funext ξ
    rw [hmild 0 ⟨le_rfl,hT.le⟩ ξ, heat_zero, one_smul, intervalIntegral.integral_same, sub_zero]
  refine ⟨T,hT,a,haW,hmild,hherm,hdivF,fun s => integral_re_inner_ader_le hν.le haW hherm hdivF s,?_,?_⟩
  · intro t ht
    simpa [ha0] using energia_decresce hν.le haW hmild hherm hdivF ht
  · intro t ht
    simpa [ha0] using energy_identity haW hmild hherm hdivF ht


/-- A material local amplitude; all fields use the historical Fourier types. -/
structure LocalEnergyWitness (ν : ℝ) (u₀ : SchwartzMap E3 E3) where
  T : ℝ
  T_pos : 0 < T
  amplitude : ℝ → E3 → C3
  boa : BoaW amplitude
  mild : ∀ t ∈ Icc 0 T, ∀ ξ, amplitude t ξ = heat ν t ξ • ahat u₀ ξ -
      ∫ s in (0:ℝ)..t, duhI ν amplitude amplitude t s ξ
  herm : ∀ t, Herm (amplitude t)
  divFree : ∀ t ξ, inner ℂ (cpx ξ) (amplitude t ξ) = 0
  rate : ∀ s : ℝ, ∫ ξ, 2 * (inner ℂ (amplitude s ξ) (ader ν amplitude 1 s ξ)).re ≤ 0
  energy : ∀ t ∈ Icc 0 T, (∫ ξ, ‖amplitude t ξ‖^2) - (∫ ξ, ‖ahat u₀ ξ‖^2) =
      ∫ s in (0:ℝ)..t, ∫ ξ, -2 * kappa ν ξ * ‖amplitude s ξ‖^2

theorem material_nonempty (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3)
    (hdiv : ∀ x, div u₀ x = 0) : Nonempty (LocalEnergyWitness ν u₀) := by
  obtain ⟨T,hT,a,ha,hm,hh,hd,hr,-,he⟩ := smooth_local_energy ν hν u₀ hdiv
  exact ⟨⟨T,hT,a,ha,hm,hh,hd,hr,he⟩⟩

noncomputable def material (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3)
    (hdiv : ∀ x, div u₀ x = 0) : LocalEnergyWitness ν u₀ :=
  Classical.choice (material_nonempty ν hν u₀ hdiv)

/-- Exact term for the original consumer's Hermitian hypothesis, at the genuine constructed solution. -/
theorem material_herm (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3)
    (hdiv : ∀ x, div u₀ x = 0) :
    ∀ t, Herm ((material ν hν u₀ hdiv).amplitude t) :=
  (material ν hν u₀ hdiv).herm

/-- Exact term for the original consumer's divergence-free hypothesis at that same solution. -/
theorem material_divFree (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3)
    (hdiv : ∀ x, div u₀ x = 0) :
    ∀ t ξ, inner ℂ (cpx ξ) ((material ν hν u₀ hdiv).amplitude t ξ) = 0 :=
  (material ν hν u₀ hdiv).divFree

theorem consumer_replay (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3)
    (hdiv : ∀ x, div u₀ x = 0) (s : ℝ) :
    let a := (material ν hν u₀ hdiv).amplitude
    ∫ ξ, 2 * (inner ℂ (a s ξ) (ader ν a 1 s ξ)).re ≤ 0 :=
  integral_re_inner_ader_le hν.le (material ν hν u₀ hdiv).boa
    (material_herm ν hν u₀ hdiv) (material_divFree ν hν u₀ hdiv) s

end ATK.NSEnergyConsumer44

#print axioms ATK.NSEnergyConsumer44.smooth_local_energy

#print axioms ATK.NSEnergyConsumer44.material_nonempty
#print axioms ATK.NSEnergyConsumer44.material
#print axioms ATK.NSEnergyConsumer44.material_herm
#print axioms ATK.NSEnergyConsumer44.material_divFree
#print axioms ATK.NSEnergyConsumer44.consumer_replay
