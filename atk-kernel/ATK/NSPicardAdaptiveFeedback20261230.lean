
import ATK.NSPicardEnergyFeedback20261230
set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia ATK.NSEnergySafeEntry
namespace ATK.NSSpectralEnergyWindow

/-- Exact admissibility for a constant enstrophy lower budget on an already
constructed solution, not a bound on a hypothetical global solution. -/
def AdaptiveBudget (v : E3 × ℝ → C3) (τ B : ℝ) : Prop :=
  0≤B ∧ ∀ q∈Icc 0 τ, B≤Q 1 (fun ξ => v (ξ,q))

noncomputable def adaptiveIntegralBudget (D : Dado) (B q : ℝ) : ℝ :=
  Q 0 D.v₀*q-D.c*B*q^2

noncomputable def adaptiveLower (D : Dado) (τ B : ℝ) (ξ : E3) : ℝ :=
  max 0 (hk D.c ξ τ*‖D.v₀ ξ‖-2*π*‖ξ‖*adaptiveIntegralBudget D B τ)

noncomputable def adaptiveUpper (D : Dado) (τ B : ℝ) (ξ : E3) : ℝ :=
  min (Rad D.M₀*((1+‖ξ‖)^4)⁻¹) (max 0 (‖D.v₀ ξ‖+2*π*‖ξ‖*adaptiveIntegralBudget D B τ))

noncomputable def adaptiveStep (D : Dado) (τ B : ℝ) : ℝ :=
  ∫ ξ, ‖ξ‖^2*(adaptiveLower D τ B ξ)^2

theorem adaptive_energy_bound {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    {τ q B : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ)
    (hB : AdaptiveBudget v τ B) :
    Q 0 (fun ξ => v (ξ,q)) + 2*D.c*B*q ≤ Q 0 D.v₀ := by
  let F := fun s => Q 0 (fun ξ => v (ξ,s)) + 2*D.c*B*s
  let F' := fun s => -(2*D.c)*Q 1 (fun ξ => v (ξ,s))+2*D.c*B
  have hsub : Icc (0:ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have hder : ∀ s∈Icc 0 τ, HasDerivWithinAt F (F' s) (Icc 0 τ) s := by
    intro s hs
    have h1 := energy_derivative_exact hF (hsub hs)
    have h2 : HasDerivWithinAt (fun x : ℝ => 2*D.c*B*x) (2*D.c*B) (Icc 0 T) s := by
      simpa using ((hasDerivAt_id s).const_mul (2*D.c*B)).hasDerivWithinAt
    exact (h1.add h2).mono hsub
  have hn : ∀ s∈Icc 0 τ, F' s≤0 := by
    intro s hs
    have h := mul_le_mul_of_nonneg_left (hB.2 s hs) (show 0≤2*D.c by positivity [D.hc])
    dsimp [F']
    linarith only [h]
  have ha : AntitoneOn F (Icc 0 τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) τ)
      (f':=F') (fun s hs => (hder s hs).continuousWithinAt) ?_ ?_
    · intro s hs
      exact (hder s (interior_subset hs)).mono interior_subset
    · intro s hs
      exact hn s (interior_subset hs)
  have h := ha ⟨le_rfl,hτ.1⟩ hq hq.1
  have hinit : (fun ξ => v (ξ,0))=D.v₀ := funext fun ξ => sol_zero (hτ.1.trans hτ.2) hv ξ
  dsimp [F] at h
  rw [hinit] at h
  simpa using h

theorem adaptive_budget_mono_time {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    {τ q B : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) (hB : AdaptiveBudget v τ B) :
    0≤adaptiveIntegralBudget D B q ∧ adaptiveIntegralBudget D B q≤adaptiveIntegralBudget D B τ := by
  let A := Q 0 D.v₀
  have hC : 0≤D.c*B := mul_nonneg D.hc.le hB.1
  have hE := adaptive_energy_bound hv hF hτ (show τ∈Icc 0 τ from ⟨hτ.1,le_rfl⟩) hB
  have hAt : 2*D.c*B*τ≤A := by
    change Q 0 (fun ξ => v (ξ,τ))+2*D.c*B*τ≤A at hE
    linarith only [hE,Q_nonneg 0 (fun ξ => v (ξ,τ))]
  have hAq : D.c*B*q≤A := by
    have hp := mul_le_mul_of_nonneg_left hq.2 hC
    have hnon := mul_nonneg hC hτ.1
    linarith only [hAt,hp,hnon]
  have hsum : D.c*B*(τ+q)≤A := by
    have hp := mul_le_mul_of_nonneg_left hq.2 hC
    linarith only [hAt,hp]
  constructor
  · unfold adaptiveIntegralBudget
    change 0≤A*q-D.c*B*q^2
    have hm := mul_nonneg (sub_nonneg.mpr hAq) hq.1
    nlinarith only [hm]
  · unfold adaptiveIntegralBudget
    change A*q-D.c*B*q^2≤A*τ-D.c*B*τ^2
    have hm := mul_nonneg (sub_nonneg.mpr hsum) (sub_nonneg.mpr hq.2)
    nlinarith only [hm]

theorem adaptive_duhamel_bound {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    {τ q B : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) (hB : AdaptiveBudget v τ B) (ξ : E3) :
    ‖Iduh D.c (Gv v) ξ q‖ ≤ 2*π*‖ξ‖*adaptiveIntegralBudget D B q := by
  have hqT : q∈Icc 0 T := ⟨hq.1,hq.2.trans hτ.2⟩
  let A := Q 0 D.v₀
  have hsub : Icc (0:ℝ) q ⊆ Icc 0 T := Icc_subset_Icc_right hqT.2
  have hI : IntervalIntegrable (fun s => Q 0 (fun ξ => v (ξ,s))) volume 0 q :=
    ((continuousOn_Q hF 0).mono (by rw [uIcc_of_le hq.1]; exact hsub)).intervalIntegrable
  have hJ : IntervalIntegrable (fun s => A-2*D.c*B*s) volume 0 q :=
    (by fun_prop : Continuous (fun s => A-2*D.c*B*s)).intervalIntegrable _ _
  have hbudget : (∫ s in (0:ℝ)..q, Q 0 (fun ξ => v (ξ,s))) ≤ adaptiveIntegralBudget D B q := by
    calc
      _ ≤ ∫ s in (0:ℝ)..q, A-2*D.c*B*s := by
        refine intervalIntegral.integral_mono_on hq.1 hI hJ fun s hs => ?_
        have h := adaptive_energy_bound hv hF hτ ⟨hs.1,hs.2.trans hq.2⟩ hB
        linarith only [h]
      _ = _ := by
        have hj : IntervalIntegrable (fun s : ℝ => 2*D.c*B*s) volume 0 q :=
          (by fun_prop : Continuous (fun s : ℝ => 2*D.c*B*s)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub intervalIntegrable_const hj,intervalIntegral.integral_const_mul,
          integral_id,intervalIntegral.integral_const]
        unfold adaptiveIntegralBudget A
        ring
  exact (duhamel_energy_bound hv hF ξ hqT).trans (mul_le_mul_of_nonneg_left hbudget (by positivity))

theorem adaptive_bracket {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q B : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) (hB : AdaptiveBudget v τ B) (ξ : E3) :
    adaptiveLower D τ B ξ ≤ ‖v (ξ,q)‖ ∧ ‖v (ξ,q)‖ ≤ adaptiveUpper D τ B ξ := by
  have hqT : q∈Icc 0 T := ⟨hq.1,hq.2.trans hτ.2⟩
  have hD := hv.duhamel (ξ,q)
  rw [duh,clamp_of_mem hqT] at hD
  have hres := (adaptive_duhamel_bound hv hF hτ hq hB ξ).trans
    (mul_le_mul_of_nonneg_left (adaptive_budget_mono_time hv hF hτ hq hB).2 (by positivity))
  have hhk : hk D.c ξ τ ≤ hk D.c ξ q := by
    unfold hk
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hq.2 (show 0≤D.c*‖ξ‖^2 by positivity [D.hc])
    linarith
  have hhk' := mul_le_mul_of_nonneg_right hhk (norm_nonneg (D.v₀ ξ))
  have hheat := mul_le_mul_of_nonneg_right (hk_le_one D.hc.le hq.1 ξ) (norm_nonneg (D.v₀ ξ))
  have heq : v (ξ,q)-Iduh D.c (Gv v) ξ q = hk D.c ξ q • D.v₀ ξ := by
    conv_lhs => rw [hD]
    abel
  have hl := norm_sub_le (v (ξ,q)) (Iduh D.c (Gv v) ξ q)
  rw [heq,norm_smul,Real.norm_of_nonneg (hk_pos D.c ξ q).le] at hl
  have hu := norm_add_le (hk D.c ξ q • D.v₀ ξ) (Iduh D.c (Gv v) ξ q)
  rw [←hD,norm_smul,Real.norm_of_nonneg (hk_pos D.c ξ q).le] at hu
  constructor
  · unfold adaptiveLower
    exact max_le (norm_nonneg _) (by linarith only [hres,hhk',hl])
  · unfold adaptiveUpper
    exact le_min ((hR q).le_inv ξ)
      ((show ‖v (ξ,q)‖≤‖D.v₀ ξ‖+2*π*‖ξ‖*adaptiveIntegralBudget D B τ by
        linarith only [hres,hheat,hu]).trans (le_max_right _ _))

theorem adaptiveLower_measurable (D : Dado) (τ B : ℝ) : Measurable (adaptiveLower D τ B) := by
  have hh : Continuous (fun ξ : E3 => hk D.c ξ τ) := by unfold hk; fun_prop
  unfold adaptiveLower
  exact measurable_const.max ((hh.measurable.mul D.cont.norm.measurable).sub
    ((continuous_norm.measurable.const_mul (2*π)).mul_const _))

theorem adaptive_bracket_bounds (D : Dado) {τ B : ℝ} (hτ : 0≤τ)
    (hb : 0≤adaptiveIntegralBudget D B τ) (ξ : E3) :
    (0≤adaptiveLower D τ B ξ ∧ adaptiveLower D τ B ξ≤Rad D.M₀*((1+‖ξ‖)^4)⁻¹) ∧
    (0≤adaptiveUpper D τ B ξ ∧ adaptiveUpper D τ B ξ≤Rad D.M₀*((1+‖ξ‖)^4)⁻¹) := by
  unfold adaptiveLower adaptiveUpper
  refine ⟨⟨le_max_left _ _,max_le (by positivity [Rad_pos D.M₀]) ?_⟩,
    ⟨le_min (by positivity [Rad_pos D.M₀]) (le_max_left _ _),min_le_left _ _⟩⟩
  have h1 := mul_le_mul_of_nonneg_right (hk_le_one D.hc.le hτ ξ) (norm_nonneg (D.v₀ ξ))
  have hD : D.M₀≤Rad D.M₀ := by unfold Rad; linarith [le_max_left D.M₀ 0,le_max_right D.M₀ 0]
  have h2 := (D.cota.le_inv ξ).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  have h3 : 0≤2*π*‖ξ‖*adaptiveIntegralBudget D B τ := by positivity
  linarith only [h1,h2,h3]

/-- Order is preserved by the lower bracket and reversed by the upper bracket. -/
theorem adaptive_bracket_order (D : Dado) (τ : ℝ) {B C : ℝ} (hBC : B≤C) (ξ : E3) :
    adaptiveLower D τ B ξ≤adaptiveLower D τ C ξ ∧ adaptiveUpper D τ C ξ≤adaptiveUpper D τ B ξ := by
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBC D.hc.le) (sq_nonneg τ)
  have hb : adaptiveIntegralBudget D C τ≤adaptiveIntegralBudget D B τ := by
    unfold adaptiveIntegralBudget
    linarith only [h]
  have hm := mul_le_mul_of_nonneg_left hb (show 0≤2*π*‖ξ‖ by positivity)
  unfold adaptiveLower adaptiveUpper
  exact ⟨max_le_max_left _ (by linarith only [hm]),min_le_min_left _ (max_le_max_left _ (by linarith only [hm]))⟩

/-- The actual solution verifies the next, stronger budget without any
fixed point or continuation hypothesis. -/
theorem adaptiveStep_admissible {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ B : ℝ} (hτ : τ∈Icc 0 T) (hB : AdaptiveBudget v τ B) :
    AdaptiveBudget v τ (adaptiveStep D τ B) := by
  have hb := (adaptive_budget_mono_time hv hF hτ (show τ∈Icc 0 τ from ⟨hτ.1,le_rfl⟩) hB).1
  refine ⟨integral_nonneg (fun _ => by positivity),?_⟩
  intro q hq
  have hqT : q∈Icc 0 T := ⟨hq.1,hq.2.trans hτ.2⟩
  have hL := integrable_weighted_profile (adaptiveLower_measurable D τ B) (Rad_pos D.M₀).le
    (show (2:ℕ)≤3 by decide) (fun ξ => (adaptive_bracket_bounds D hτ.1 hb ξ).1)
  have hE := integrable_Q (m:=4) (k:=1) (by decide) (hF.cont_slice hqT) (hR q)
  unfold adaptiveStep Q
  apply integral_mono hL hE
  intro ξ
  simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (adaptive_bracket_bounds D hτ.1 hb ξ).1.1
    (adaptive_bracket hv hF hR hτ hq hB ξ).1 2) (show 0≤‖ξ‖^2 by positivity)

/-- Monotonicity of the scalar self-map on the nonnegative-residual domain. -/
theorem adaptiveStep_mono (D : Dado) {τ B C : ℝ} (hτ : 0≤τ)
    (hB : 0≤adaptiveIntegralBudget D B τ) (hC : 0≤adaptiveIntegralBudget D C τ) (hBC : B≤C) :
    adaptiveStep D τ B≤adaptiveStep D τ C := by
  have hLB := integrable_weighted_profile (adaptiveLower_measurable D τ B) (Rad_pos D.M₀).le
    (show (2:ℕ)≤3 by decide) (fun ξ => (adaptive_bracket_bounds D hτ hB ξ).1)
  have hLC := integrable_weighted_profile (adaptiveLower_measurable D τ C) (Rad_pos D.M₀).le
    (show (2:ℕ)≤3 by decide) (fun ξ => (adaptive_bracket_bounds D hτ hC ξ).1)
  unfold adaptiveStep
  exact integral_mono hLB hLC (fun ξ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (adaptive_bracket_bounds D hτ hB ξ).1.1 (adaptive_bracket_order D τ hBC ξ).1 2)
    (by positivity))

/-- The first update coincides exactly with the previous lower enstrophy
producer. Higher orders are computed by the same independent operator. -/
noncomputable def adaptiveIterate (D : Dado) (τ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => adaptiveStep D τ (adaptiveIterate D τ n)

theorem adaptiveIterate_first (D : Dado) (τ : ℝ) :
    adaptiveIterate D τ 1=picardLowerEnstrophy D τ := by
  change adaptiveStep D τ 0 = _
  unfold adaptiveStep picardLowerEnstrophy adaptiveLower picardLowerProfile spectralFloor adaptiveIntegralBudget
  simp only [mul_zero,zero_mul,sub_zero]
  congr 1
  funext ξ
  ring_nf

theorem adaptiveIterate_admissible {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ : ℝ} (hτ : τ∈Icc 0 T) (n : ℕ) : AdaptiveBudget v τ (adaptiveIterate D τ n) := by
  induction n with
  | zero => exact ⟨le_rfl,fun q _ => Q_nonneg 1 (fun ξ => v (ξ,q))⟩
  | succ n ih => exact adaptiveStep_admissible hv hF hR hτ ih

theorem adaptiveIterate_monotone {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ : ℝ} (hτ : τ∈Icc 0 T) : Monotone (adaptiveIterate D τ) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact (adaptiveIterate_admissible hv hF hR hτ 1).1
  | succ n ih =>
    change adaptiveStep D τ (adaptiveIterate D τ n)≤adaptiveStep D τ (adaptiveIterate D τ (n+1))
    have hB := adaptiveIterate_admissible hv hF hR hτ n
    have hC := adaptiveIterate_admissible hv hF hR hτ (n+1)
    exact adaptiveStep_mono D hτ.1
      (adaptive_budget_mono_time hv hF hτ (show τ∈Icc 0 τ from ⟨hτ.1,le_rfl⟩) hB).1
      (adaptive_budget_mono_time hv hF hτ (show τ∈Icc 0 τ from ⟨hτ.1,le_rfl⟩) hC).1 ih

#print axioms adaptive_energy_bound
#print axioms adaptive_budget_mono_time
#print axioms adaptive_duhamel_bound
#print axioms adaptive_bracket
#print axioms adaptiveLower_measurable
#print axioms adaptive_bracket_bounds
#print axioms adaptive_bracket_order
#print axioms adaptiveStep_admissible
#print axioms adaptiveStep_mono
#print axioms adaptiveIterate_first
#print axioms adaptiveIterate_admissible
#print axioms adaptiveIterate_monotone

noncomputable def adaptiveLimit (D : Dado) (τ : ℝ) : ℝ :=
  ⨆ n, adaptiveIterate D τ n

theorem adaptive_limit_admissible {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ : ℝ} (hτ : τ∈Icc 0 T) :
    AdaptiveBudget v τ (adaptiveLimit D τ) ∧ Tendsto (adaptiveIterate D τ) atTop (𝓝 (adaptiveLimit D τ)) := by
  have hbdd : BddAbove (range (adaptiveIterate D τ)) := by
    refine ⟨Q 1 (fun ξ => v (ξ,0)),?_⟩
    rintro _ ⟨n,rfl⟩
    exact (adaptiveIterate_admissible hv hF hR hτ n).2 0 ⟨le_rfl,hτ.1⟩
  constructor
  · constructor
    · exact le_ciSup hbdd 0
    · intro q hq
      exact ciSup_le (fun n => (adaptiveIterate_admissible hv hF hR hτ n).2 q hq)
  · exact tendsto_atTop_ciSup (adaptiveIterate_monotone hv hF hR hτ) hbdd

/-- The entire monotone chain converges to a genuine fixed point. Dominated
convergence uses the same complete Picard tail, not a finite grid. -/
theorem adaptive_limit_fixedpoint {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ : ℝ} (hτ : τ∈Icc 0 T) :
    adaptiveStep D τ (adaptiveLimit D τ)=adaptiveLimit D τ := by
  obtain ⟨hA,hlim⟩ := adaptive_limit_admissible hv hF hR hτ
  let B := adaptiveIterate D τ
  let L := adaptiveLimit D τ
  let R := Rad D.M₀
  have hdom : ∀ n, ∀ᵐ ξ : E3 ∂volume,
      ‖‖ξ‖^2*(adaptiveLower D τ (B n) ξ)^2‖≤R^2*((1+‖ξ‖)^5)⁻¹ := by
    intro n
    have hn := adaptiveIterate_admissible hv hF hR hτ n
    have hb := (adaptive_budget_mono_time hv hF hτ (show τ∈Icc 0 τ from ⟨hτ.1,le_rfl⟩) hn).1
    refine Eventually.of_forall fun ξ => ?_
    have h := (adaptive_bracket_bounds D hτ.1 hb ξ).1
    rw [Real.norm_of_nonneg (show 0≤‖ξ‖^2*(adaptiveLower D τ (B n) ξ)^2 by positivity)]
    have hr : ‖ξ‖^2 ≤ (1+‖ξ‖)^3 :=
      (pow_le_pow_left₀ (norm_nonneg _) (show ‖ξ‖≤1+‖ξ‖ by linarith) 2).trans
        (pow_le_pow_right₀ (show 1≤1+‖ξ‖ by linarith [norm_nonneg ξ]) (by decide : (2:ℕ)≤3))
    have hs := pow_le_pow_left₀ h.1 h.2 2
    calc
      _ ≤ (1+‖ξ‖)^3*(R*((1+‖ξ‖)^4)⁻¹)^2 :=
        mul_le_mul hr hs (sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hdct : Tendsto (fun n => adaptiveStep D τ (B n)) atTop (𝓝 (adaptiveStep D τ L)) := by
    unfold adaptiveStep
    apply tendsto_integral_of_dominated_convergence (fun ξ : E3 => R^2*((1+‖ξ‖)^5)⁻¹)
    · intro n
      exact ((continuous_norm.measurable.pow_const 2).mul ((adaptiveLower_measurable D τ (B n)).pow_const 2)).aestronglyMeasurable
    · exact (integrable_inv_pow (m:=5) (by decide)).const_mul (R^2)
    · exact hdom
    · refine Eventually.of_forall fun ξ => ?_
      have hc : Continuous (fun b => ‖ξ‖^2*(adaptiveLower D τ b ξ)^2) := by
        unfold adaptiveLower adaptiveIntegralBudget
        fun_prop
      exact hc.continuousAt.tendsto.comp hlim
  have hshift : Tendsto (fun n => adaptiveStep D τ (B n)) atTop (𝓝 L) := by
    exact hlim.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hdct hshift

/-- Fixed point bound on the actual solution, stronger than every finite
iterate. This is a spectral residual limit, not a PDE continuation limit. -/
theorem adaptive_limit_bracket {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) (ξ : E3) :
    adaptiveLower D τ (adaptiveLimit D τ) ξ≤‖v (ξ,q)‖ ∧
    ‖v (ξ,q)‖≤adaptiveUpper D τ (adaptiveLimit D τ) ξ :=
  adaptive_bracket hv hF hR hτ hq (adaptive_limit_admissible hv hF hR hτ).1 ξ

#print axioms adaptive_limit_admissible
#print axioms adaptive_limit_fixedpoint
#print axioms adaptive_limit_bracket


noncomputable def adaptiveLimitUpperE (D : Dado) (τ : ℝ) : ℝ :=
  ∫ ξ, ‖ξ‖^2*(adaptiveUpper D τ (adaptiveLimit D τ) ξ)^2

noncomputable def adaptiveLimitLowerY (D : Dado) (τ : ℝ) : ℝ :=
  ∫ ξ, ‖ξ‖^3*(adaptiveLower D τ (adaptiveLimit D τ) ξ)^2

theorem adaptiveUpper_measurable (D : Dado) (τ B : ℝ) : Measurable (adaptiveUpper D τ B) := by
  unfold adaptiveUpper
  exact (measurable_const.mul (((measurable_const.add continuous_norm.measurable).pow_const 4).inv)).min
    (measurable_const.max (D.cont.norm.measurable.add
      ((continuous_norm.measurable.const_mul (2*π)).mul_const _)))

/-- Absolute integral controls at the genuine fixed point. -/
theorem adaptive_limit_integrated {D : Dado} {T : ℝ} {v : E3 × ℝ → C3}
    (hv : Sol D T v) (hF : SolF D.c T v)
    (hR : ∀ s, Cota 4 (Rad D.M₀) (fun ξ => v (ξ,s)))
    {τ q : ℝ} (hτ : τ∈Icc 0 T) (hq : q∈Icc 0 τ) :
    adaptiveLimitLowerY D τ ≤ momentPower 3 (fun ξ => v (ξ,q)) ∧
    Q 1 (fun ξ => v (ξ,q)) ≤ adaptiveLimitUpperE D τ := by
  let B := adaptiveLimit D τ
  have hB := (adaptive_limit_admissible hv hF hR hτ).1
  have hb := (adaptive_budget_mono_time hv hF hτ (show τ∈Icc 0 τ from ⟨hτ.1,le_rfl⟩) hB).1
  have hqT : q∈Icc 0 T := ⟨hq.1,hq.2.trans hτ.2⟩
  have hL := integrable_weighted_profile (adaptiveLower_measurable D τ B) (Rad_pos D.M₀).le
    (show (3:ℕ)≤3 by decide) (fun ξ => (adaptive_bracket_bounds D hτ.1 hb ξ).1)
  have hU := integrable_weighted_profile (adaptiveUpper_measurable D τ B) (Rad_pos D.M₀).le
    (show (2:ℕ)≤3 by decide) (fun ξ => (adaptive_bracket_bounds D hτ.1 hb ξ).2)
  obtain ⟨C5,hC5⟩ := hF.pesos 5
  have hY := momentPower_integrable (hF.cont_slice hqT) 3 (hC5 q hqT)
  have hE := integrable_Q (m:=4) (k:=1) (by decide) (hF.cont_slice hqT) (hR q)
  constructor
  · unfold adaptiveLimitLowerY momentPower
    exact integral_mono hL hY (fun ξ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (adaptive_bracket_bounds D hτ.1 hb ξ).1.1
        (adaptive_limit_bracket hv hF hR hτ hq ξ).1 2) (by positivity))
  · unfold Q adaptiveLimitUpperE
    apply integral_mono hE hU
    intro ξ
    simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (adaptive_limit_bracket hv hF hR hτ hq ξ).2 2) (show 0≤‖ξ‖^2 by positivity)

/-- The exact limiting adaptive feedback, computed entirely from the datum,
replays the original O3/global smoothness consumer. -/
theorem global_of_intrinsic_adaptive_limit (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x=0) {τ η : ℝ}
    (hτ : τ∈Ico 0 (T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀))
    (hη : 0<η) (hηc : η≤4*π^2*ν)
    (hA0 : 0<Q 0 (v0S S))
    (hmargin : 2*π^5*(adaptiveLimitUpperE (dadoNS ν hν S) τ)^2 ≤
      (4*π^2*ν-η)^2*adaptiveLimitLowerY (dadoNS ν hν S) τ)
    (hbudget : momentPower 1 (v0S S) ≤ angularCap (4*π^2*ν) +
      2*η*((angularCap (4*π^2*ν))^3/(Q 0 (v0S S))^2)*τ) :
    modeloNS.GlobalSmooth (ν,(S:E3→E3)) := by
  let D := dadoNS ν hν S
  let T := T₀ D.c D.M₀
  have hT : 0<T := T₀_pos D.hc D.M₀
  obtain ⟨v,hv,hR,hd,hh⟩ := existe_local_sim D (ip_v0 S hdiv) (herm_v0 S)
  have hF := solF_of_sol hν hT hv hd hh
  refine global_of_uniform_spectral_budget_initial_energy ν hν S hdiv hT hv hd hh
    hτ hη hηc hA0 ?_ hbudget
  intro q hq
  obtain ⟨hY,hE⟩ := adaptive_limit_integrated hv hF hR (Ico_subset_Icc_self hτ) hq
  have hE' := pow_le_pow_left₀ (Q_nonneg 1 (fun ξ => v (ξ,q))) hE 2
  have hmul := mul_le_mul_of_nonneg_left hE' (show 0≤2*π^5 by positivity)
  exact hmul.trans (hmargin.trans (mul_le_mul_of_nonneg_left hY (sq_nonneg _)))

#print axioms adaptiveUpper_measurable
#print axioms adaptive_limit_integrated
#print axioms global_of_intrinsic_adaptive_limit

end ATK.NSSpectralEnergyWindow

