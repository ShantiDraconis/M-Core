import ATK.NSExistencia
import ATK.NSEnergyConsumer44

open MeasureTheory Set Filter Topology ComplexConjugate
open scoped Real ContDiff

namespace ATK.NSPhysicalEnergy45
open ATK.LigacaoNS ATK.NSFourierBase ATK.NSPicard ATK.NSMild ATK.NSSuave ATK.NSTempo
 ATK.NSSimetria ATK.NSFisico ATK.NSDado ATK.NSEnergia ATK.NSEnergyIdentity44
 ATK.NSEnergyConsumer44 ATK.NSExistencia ATK.NSPlancherel ATK.NSPressao

variable {ν T : ℝ} {a₀ : E3 → C3} {a : ℝ → E3 → C3}

theorem norm_re3_eq_of_real {v : C3} (h : cj3 v = v) : ‖re3 v‖ = ‖v‖ := by
  rw [← norm_cpx, cpx_re3 h]

theorem physical_energy_eq (ha : BoaW a) (hh : ∀ t, Herm (a t)) (t : ℝ) :
    (∫ x, ‖Uf ν a (x,t)‖^2) = ∫ ξ, ‖a t ξ‖^2 := by
  obtain ⟨A, -, hA⟩ := ha.bound 4
  calc
    _ = ∫ x, ‖Vf (a t) x‖^2 := by
      apply integral_congr_ae
      filter_upwards with x
      change ‖re3 (Vf (ader ν a 0 t) x)‖^2 = _
      rw [ader_zero, norm_re3_eq_of_real (Vf_real (hh t) x)]
    _ = _ := (integral_norm_sq_Vf (ha.cont_s t).aestronglyMeasurable (hA t)).2

theorem herm_cj {f : E3 → C3} (hh : Herm f) (j : Fin 3) :
    Herm (fun ξ => cj j ξ • f ξ) := by
  intro ξ
  change cj j (-ξ) • f (-ξ) = cj3 (cj j ξ • f ξ)
  rw [hh ξ, cj3_smul]
  congr 1
  norm_num [cj, mul_neg]
  exact Or.inl (by rw [show (2 : ℂ) = (2 : ℂ) by rfl]; exact (map_ofNat (starRingEnd ℂ) 2).symm)

theorem cj_square_sum (f : E3 → C3) (ξ : E3) :
    (∑ j : Fin 3, ‖cj j ξ • f ξ‖^2) = 4 * π^2 * ‖ξ‖^2 * ‖f ξ‖^2 := by
  simp only [norm_smul, cj, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_mul]
  norm_num

theorem physical_enstrophy_eq (ha : BoaW a)
    (hm : ∀ t ∈ Icc 0 T, ∀ ξ, a t ξ = heat ν t ξ • a₀ ξ -
       ∫ s in (0:ℝ)..t, duhI ν a a t s ξ)
    (hh : ∀ t, Herm (a t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, gradSq (fatia (Uf ν a) t) x) =
    ∫ ξ, 4 * π^2 * ‖ξ‖^2 * ‖a t ξ‖^2 := by
  obtain ⟨A, _, hA⟩ := ha.bound 5
  let g : Fin 3 → E3 → C3 := fun j ξ => cj j ξ • a t ξ
  have hgm : ∀ j, AEStronglyMeasurable (g j) := fun j =>
    ((continuous_cj j).smul (ha.cont_s t)).aestronglyMeasurable
  have hgb : ∀ j ξ, ‖g j ξ‖ ≤ (2 * π * A) * (w 4 ξ)⁻¹ :=
    fun j ξ => norm_cj_smul_le (hA t) j ξ
  have hP := fun j => integral_norm_sq_Vf (hgm j) (hgb j)
  have hgi : ∀ j, Integrable fun ξ => ‖g j ξ‖^2 := fun j => by
    have h := memLp_two_of_bound (hgm j) (hgb j)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hpoint : ∀ j x, ‖dX j (fatia (Uf ν a) t) x‖^2 = ‖Vf (g j) x‖^2 := by
    intro j x
    rw [dX_Uf ha hm ht j x]
    have hg : mulC (cj j) (ader ν a) 0 t = g j := by
      funext ξ; simp [g, mulC, ader_zero]
    rw [V, hg, norm_re3_eq_of_real (Vf_real (herm_cj (hh t) j) x)]
  calc
    _ = ∫ x, ∑ j : Fin 3, ‖Vf (g j) x‖^2 := by
      apply integral_congr_ae
      filter_upwards with x
      exact Finset.sum_congr rfl fun j _ => hpoint j x
    _ = ∑ j : Fin 3, ∫ x, ‖Vf (g j) x‖^2 := integral_finsetSum _ (fun j _ => (hP j).1)
    _ = ∑ j : Fin 3, ∫ ξ, ‖g j ξ‖^2 := Finset.sum_congr rfl fun j _ => (hP j).2
    _ = ∫ ξ, ∑ j : Fin 3, ‖g j ξ‖^2 := (integral_finsetSum _ (fun j _ => hgi j)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall (cj_square_sum (a t)))

theorem physical_energy_identity (ha : BoaW a)
    (hm : ∀ t ∈ Icc 0 T, ∀ ξ, a t ξ = heat ν t ξ • a₀ ξ -
       ∫ s in (0:ℝ)..t, duhI ν a a t s ξ)
    (hh : ∀ t, Herm (a t)) (hd : ∀ t ξ, inner ℂ (cpx ξ) (a t ξ) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, ‖Uf ν a (x,t)‖^2) - (∫ x, ‖Uf ν a (x,0)‖^2) =
    ∫ s in (0:ℝ)..t, -2 * ν * ∫ x, gradSq (fatia (Uf ν a) s) x := by
  rw [physical_energy_eq ha hh, physical_energy_eq ha hh, energy_identity ha hm hh hd ht]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  change (∫ ξ, -2 * kappa ν ξ * ‖a s ξ‖^2) = -2 * ν * ∫ x, gradSq (fatia (Uf ν a) s) x
  rw [physical_enstrophy_eq ha hm hh hs', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold kappa
  ring

theorem physical_energy_le (hν : 0 ≤ ν) (ha : BoaW a)
    (hm : ∀ t ∈ Icc 0 T, ∀ ξ, a t ξ = heat ν t ξ • a₀ ξ -
       ∫ s in (0:ℝ)..t, duhI ν a a t s ξ)
    (hh : ∀ t, Herm (a t)) (hd : ∀ t ξ, inner ℂ (cpx ξ) (a t ξ) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, ‖Uf ν a (x,t)‖^2) ≤ ∫ x, ‖Uf ν a (x,0)‖^2 := by
  rw [physical_energy_eq ha hh, physical_energy_eq ha hh]
  exact energia_decresce hν ha hm hh hd ht


/-- Construct a genuine local PDE solution from the *same* amplitude whose
energy identity was proved, not from a separately chosen existence witness. -/
theorem material_local_solution (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3)
    (hd : ∀ x, div u₀ x = 0) :
    let W := material ν hν u₀ hd
    SolucaoLocal ν u₀ W.T (Uf ν W.amplitude) (Pf ν W.amplitude) := by
  let W := material ν hν u₀ hd
  change SolucaoLocal ν u₀ W.T (Uf ν W.amplitude) (Pf ν W.amplitude)
  have hb := amp_ader W.boa W.mild
  have hp := amp_pk W.boa W.mild
  obtain ⟨A, hA0, hA⟩ := W.boa.bound 5
  have hsub : univ ×ˢ Ico 0 W.T ⊆ (univ : Set E3) ×ˢ Icc 0 W.T :=
    prod_mono subset_rfl Ico_subset_Icc_self
  refine ⟨?_, ?_, fun x => ?_, fun x t ht => ?_, fun x t ht => ?_, fun T' hT' => ?_⟩
  · exact (re3L.contDiff.comp_contDiffOn (hb.contDiffOn_V_infty W.T_pos)).mono hsub
  · exact (re0L.contDiff.comp_contDiffOn (hp.contDiffOn_V_infty W.T_pos)).mono hsub
  · have ha0 : W.amplitude 0 = ahat u₀ := by
      funext ξ
      rw [W.mild 0 ⟨le_rfl, W.T_pos.le⟩ ξ, heat_zero, one_smul, intervalIntegral.integral_same, sub_zero]
    show re3 (V (ader ν W.amplitude 0) (x, 0)) = u₀ x
    simp only [V, ader_zero, ha0, Vf_ahat, re3_cpx]
  · exact NSEq_Uf W.boa W.mild W.herm W.divFree ht x
  · exact div_Uf W.boa W.mild W.divFree (Ico_subset_Icc_self ht) x
  · refine ⟨A ^ 2 * I4 + 3 * ((2 * π * A) ^ 2 * I4), fun t ht => ?_⟩
    have htT : t ∈ Icc 0 W.T := ⟨ht.1, ht.2.trans hT'.le⟩
    have hI4 := I4_nonneg
    obtain ⟨hE1, hE2⟩ := energia_Uf W.boa W.mild hA0 hA htT
    obtain ⟨hG1, hG2⟩ := enstrofia_Uf W.boa W.mild hA0 hA htT
    refine ⟨⟨hE1, hE2.trans ?_⟩, hG1, hG2.trans ?_⟩
    · have : 0 ≤ 3 * ((2 * π * A) ^ 2 * I4) := by positivity
      linarith
    · have : 0 ≤ A ^ 2 * I4 := by positivity
      linarith

theorem material_physical_identity (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3)
    (hd : ∀ x, div u₀ x = 0) :
    let W := material ν hν u₀ hd
    ∀ t ∈ Icc 0 W.T,
      (∫ x, ‖Uf ν W.amplitude (x,t)‖^2) - (∫ x, ‖u₀ x‖^2) =
      ∫ s in (0:ℝ)..t, -2 * ν * ∫ x, gradSq (fatia (Uf ν W.amplitude) s) x := by
  dsimp only
  let W := material ν hν u₀ hd
  intro t ht
  have he := physical_energy_identity W.boa W.mild W.herm W.divFree ht
  have h0 := (material_local_solution ν hν u₀ hd).2.2.1
  have he0 : (∫ x, ‖Uf ν W.amplitude (x,0)‖^2) = ∫ x, ‖u₀ x‖^2 :=
    integral_congr_ae (Eventually.of_forall fun x => by change ‖Uf ν W.amplitude (x,0)‖^2 = ‖u₀ x‖^2; exact congrArg (fun v : E3 => ‖v‖^2) (h0 x))
  rw [he0] at he
  exact he

/-- Existence with the *actual* finite-energy bound, now in the original
physical model. This is not the universal inequality for arbitrary local solutions. -/
theorem local_exists_with_energy :
    ∀ d : ℝ × (E3 → E3), Admissivel d →
      ∃ T : ℝ, 0 < T ∧ ∃ U P, SolucaoLocal d.1 d.2 T U P ∧
        (∀ t ∈ Ico 0 T, ∫ x, ‖U (x,t)‖^2 ≤ ∫ x, ‖d.2 x‖^2) ∧
        (∀ t ∈ Ico 0 T, (∫ x, ‖U (x,t)‖^2) - (∫ x, ‖d.2 x‖^2) =
          ∫ s in (0:ℝ)..t, -2 * d.1 * ∫ x, gradSq (fatia U s) x) := by
  rintro ⟨ν, u₀f⟩ ⟨hν, ⟨u₀, hu₀⟩, hd⟩
  simp only at hν hd hu₀ ⊢
  subst hu₀
  let W := material ν hν u₀ hd
  refine ⟨W.T, W.T_pos, Uf ν W.amplitude, Pf ν W.amplitude,
      material_local_solution ν hν u₀ hd, ?_, ?_⟩
  · intro t ht
    have he := physical_energy_le hν.le W.boa W.mild W.herm W.divFree (Ico_subset_Icc_self ht)
    have h0 := (material_local_solution ν hν u₀ hd).2.2.1
    have he0 : (∫ x, ‖Uf ν W.amplitude (x,0)‖^2) = ∫ x, ‖u₀ x‖^2 :=
      integral_congr_ae (Eventually.of_forall fun x => by change ‖Uf ν W.amplitude (x,0)‖^2 = ‖u₀ x‖^2; exact congrArg (fun v : E3 => ‖v‖^2) (h0 x))
    rw [he0] at he
    exact he
  · intro t ht
    exact material_physical_identity ν hν u₀ hd t (Ico_subset_Icc_self ht)


/-- Actual time integrability of the gradient energy on the constructed
local interval: no reliance on the default value of a divergent integral. -/
theorem physical_enstrophy_intervalIntegrable (ha : BoaW a)
    (hm : ∀ t ∈ Icc 0 T, ∀ ξ, a t ξ = heat ν t ξ • a₀ ξ -
       ∫ s in (0:ℝ)..t, duhI ν a a t s ξ)
    (hh : ∀ t, Herm (a t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => ∫ x, gradSq (fatia (Uf ν a) s) x) volume 0 t := by
  obtain ⟨A,hA0,hA⟩ := ha.bound 4
  obtain ⟨B,hB0,hB⟩ := ha.bound 2
  let C := 4 * π^2 * A * B
  let g : ℝ × E3 → ℝ := fun p => 4 * π^2 * ‖p.2‖^2 * ‖a p.1 p.2‖^2
  have hc : Continuous g := by
    have h := ha.cont
    dsimp [g]
    fun_prop
  have h1 : Integrable (fun _ : ℝ => C) (volume.restrict (uIoc 0 t)) :=
    integrableOn_const (by simp [uIoc])
  have hdom : Integrable (fun p : ℝ × E3 => C * (w 4 p.2)⁻¹)
      ((volume.restrict (uIoc 0 t)).prod volume) := h1.mul_prod integrable_w_inv
  have hg : Integrable g ((volume.restrict (uIoc 0 t)).prod volume) := by
    refine hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall fun ⟨s,ξ⟩ => ?_)
    dsimp [g,C]
    rw [abs_of_nonneg (by positivity)]
    have h2 : ‖ξ‖^2 * ‖a s ξ‖ ≤ B := by
      calc
        _ ≤ w 2 ξ * (B * (w 2 ξ)⁻¹) :=
          mul_le_mul (norm_sq_le_w2 ξ) (hB s ξ) (norm_nonneg _) (w_pos 2 ξ).le
        _ = B := by field_simp [(w_pos 2 ξ).ne']
    calc
      _ = 4 * π^2 * (‖a s ξ‖ * (‖ξ‖^2 * ‖a s ξ‖)) := by ring
      _ ≤ 4 * π^2 * ((A * (w 4 ξ)⁻¹) * B) := by
        gcongr
        exact mul_nonneg hA0 (inv_pos.mpr (w_pos 4 ξ)).le
        exact hA s ξ
      _ = _ := by ring
  rw [intervalIntegrable_iff]
  refine hg.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  have hsT : s ∈ Icc 0 T := mem_Icc_of_uIoc ⟨le_rfl, ht.1.trans ht.2⟩ ht hs
  exact (physical_enstrophy_eq ha hm hh hsT).symm

theorem local_dissipation_budget (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3)
    (hd : ∀ x, div u₀ x = 0) :
    let W := material ν hν u₀ hd
    ∀ t ∈ Icc 0 W.T,
      IntervalIntegrable (fun s => ∫ x, gradSq (fatia (Uf ν W.amplitude) s) x) volume 0 t ∧
      (∫ s in (0:ℝ)..t, ∫ x, gradSq (fatia (Uf ν W.amplitude) s) x) ≤
        (∫ x, ‖u₀ x‖^2) / (2*ν) := by
  dsimp only
  let W := material ν hν u₀ hd
  intro t ht
  refine ⟨physical_enstrophy_intervalIntegrable W.boa W.mild W.herm ht, ?_⟩
  have he := material_physical_identity ν hν u₀ hd t ht
  rw [intervalIntegral.integral_const_mul] at he
  have hn : 0 ≤ ∫ x, ‖Uf ν W.amplitude (x,t)‖^2 := by
    exact integral_nonneg fun x => sq_nonneg _
  apply (le_div_iff₀ (by positivity : 0 < 2*ν)).2
  nlinarith

end ATK.NSPhysicalEnergy45

#print axioms ATK.NSPhysicalEnergy45.norm_re3_eq_of_real
#print axioms ATK.NSPhysicalEnergy45.physical_energy_eq
#print axioms ATK.NSPhysicalEnergy45.herm_cj
#print axioms ATK.NSPhysicalEnergy45.cj_square_sum
#print axioms ATK.NSPhysicalEnergy45.physical_enstrophy_eq
#print axioms ATK.NSPhysicalEnergy45.physical_energy_identity
#print axioms ATK.NSPhysicalEnergy45.physical_energy_le

#print axioms ATK.NSPhysicalEnergy45.material_local_solution
#print axioms ATK.NSPhysicalEnergy45.material_physical_identity
#print axioms ATK.NSPhysicalEnergy45.local_exists_with_energy

#print axioms ATK.NSPhysicalEnergy45.physical_enstrophy_intervalIntegrable
#print axioms ATK.NSPhysicalEnergy45.local_dissipation_budget
