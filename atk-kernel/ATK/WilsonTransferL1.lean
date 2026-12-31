import ATK.WilsonTransferAveraged

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory Filter Topology
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance : MeasurableSpace (SU N) := borel _
local instance : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)

def clip (n : ℕ) (x : ℝ) : ℝ := max (-(n:ℝ)) (min (n:ℝ) x)

theorem clip_bound (n : ℕ) (x : ℝ) : |clip n x| ≤ n := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_left _ _)

theorem clip_abs (n : ℕ) (x : ℝ) : |clip n x| ≤ |x| := by
  apply abs_le.mpr
  constructor
  · unfold clip
    by_cases h : x ≤ n
    · rw [min_eq_right h]
      exact (neg_abs_le x).trans (le_max_right _ _)
    · rw [min_eq_left (le_of_not_ge h)]
      exact (neg_nonpos.mpr (abs_nonneg x)).trans ((by positivity : (0:ℝ) ≤ n).trans (le_max_right _ _))
  · unfold clip
    exact max_le ((neg_nonpos.mpr (by positivity : (0:ℝ) ≤ n)).trans (abs_nonneg _))
      ((min_le_right _ _).trans (le_abs_self _))

theorem clip_eventually (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, clip n x = x := by
  obtain ⟨n,hn⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop n] with m hm
  have h := hn.trans (Nat.cast_le.mpr hm)
  have hx := abs_le.mp h
  simp [clip, min_eq_right hx.2, max_eq_right hx.1]

theorem L1_form_nonneg {β : ℝ} (hb : 0 ≤ β)
    {f : XX → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    (hinv : ∀ g V, f (acaoP g V) = f V) :
    0 ≤ ∫ z, f z.1 * f z.2 * Kbar β z.1 z.2 ∂(μ.prod μ) := by
  let F : ℕ → XX × XX → ℝ := fun n z => clip n (f z.1) * clip n (f z.2) * Kbar β z.1 z.2
  let B : XX × XX → ℝ := fun z => |f z.1| * |f z.2| * Real.exp (|β| * stepBound d L N)
  have hB : Integrable B (μ.prod μ) := (hi.abs.mul_prod hi.abs).mul_const _
  have hm (n : ℕ) : Measurable (fun x => clip n (f x)) :=
    measurable_const.max (measurable_const.min hf)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (μ.prod μ) :=
    (((hm n).comp measurable_fst).mul ((hm n).comp measurable_snd) |>.mul
      (Kbar_measurable β)).aestronglyMeasurable
  have hbnd (n : ℕ) : ∀ᵐ z ∂(μ.prod μ), ‖F n z‖ ≤ B z := by
    refine ae_of_all _ fun z => ?_
    dsimp [F,B]
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (clip_abs _ _) (clip_abs _ _) (abs_nonneg _) (abs_nonneg _))
      (Kbar_bound _ _ _) (abs_nonneg _) (by positivity)
  have hlim : ∀ᵐ z ∂(μ.prod μ), Tendsto (fun n => F n z) atTop
      (𝓝 (f z.1 * f z.2 * Kbar β z.1 z.2)) := by
    refine ae_of_all _ fun z => ?_
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [clip_eventually (f z.1), clip_eventually (f z.2)] with n h1 h2
    simp [F,h1,h2]
  have ht := tendsto_integral_of_dominated_convergence B hF hB hbnd hlim
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
  intro n
  exact Kbar_form_nonneg hb (hm n) (by positivity) (fun x => clip_bound n (f x))
    (fun g V => by rw [hinv])

#print axioms clip_bound
#print axioms clip_abs
#print axioms clip_eventually
#print axioms L1_form_nonneg
end ATK.WilsonTransferPositive
