import ATK.ZetaSimetria
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Exact historical geometry definitions from ComplexTransition.lean.
   These are geometric states, not proven zeta zeros. -/
namespace Universe00.RHGeometry

structure ComplexNodeGeometry where
  n : ℕ
  t : ℝ
  t_pos : 0 < t

namespace ComplexNodeGeometry
def a_n (g : ComplexNodeGeometry) : ℝ := 2.5 + g.n
def b (g : ComplexNodeGeometry) : ℝ := g.t
noncomputable def Z_n (g : ComplexNodeGeometry) : ℝ :=
  Real.sqrt (g.a_n ^ 2 + g.b ^ 2)
def s1 (g : ComplexNodeGeometry) : ℂ := ⟨0.5, g.t⟩
noncomputable def phase_angle (g : ComplexNodeGeometry) : ℝ :=
  Real.arctan (g.b / g.a_n)

theorem a_pos (g : ComplexNodeGeometry) : 0 < g.a_n := by unfold a_n; positivity
theorem b_pos (g : ComplexNodeGeometry) : 0 < g.b := g.t_pos

theorem Z_n_pos (g : ComplexNodeGeometry) : 0 < g.Z_n := by
  unfold Z_n
  exact Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos (a_pos g), sq_nonneg g.b])

theorem phase_angle_bounded (g : ComplexNodeGeometry) :
    -Real.pi / 2 < g.phase_angle ∧ g.phase_angle < Real.pi / 2 := by
  refine ⟨?_, Real.arctan_lt_pi_div_two _⟩
  rw [neg_div]
  exact Real.neg_pi_div_two_lt_arctan _
end ComplexNodeGeometry

structure TransitionOperator where
  max_nodes : ℕ
  max_nodes_pos : 0 < max_nodes

namespace TransitionOperator
noncomputable def distance_metric (op : TransitionOperator)
    (geometries : List ComplexNodeGeometry) : ℝ :=
  geometries.foldl (fun acc g => acc + 1 / g.Z_n) 0

theorem fold_distance (l : List ComplexNodeGeometry) (a : ℝ) :
    l.foldl (fun acc g => acc + 1/g.Z_n) a = a + (l.map fun g => 1/g.Z_n).sum := by
  induction l generalizing a with
  | nil => simp
  | cons h t ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    ring

theorem distance_metric_nonneg (op : TransitionOperator)
    (geometries : List ComplexNodeGeometry) : 0 ≤ op.distance_metric geometries := by
  unfold distance_metric
  rw [fold_distance, zero_add]
  exact List.sum_nonneg (by intro x hx; obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx; positivity [g.Z_n_pos])

theorem distance_metric_pos (op : TransitionOperator)
    (geometries : List ComplexNodeGeometry) (h : geometries ≠ []) :
    0 < op.distance_metric geometries := by
  unfold distance_metric
  rw [fold_distance, zero_add]
  cases geometries with
  | nil => contradiction
  | cons g gs =>
    simp only [List.map_cons, List.sum_cons]
    have h0 : 0 ≤ (gs.map fun g => 1/g.Z_n).sum :=
      List.sum_nonneg (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; positivity [q.Z_n_pos])
    exact add_pos_of_pos_of_nonneg (by positivity [g.Z_n_pos]) h0

noncomputable def apply (op : TransitionOperator) (source : ℂ)
    (geometries : List ComplexNodeGeometry) : ℂ :=
  let d := op.distance_metric geometries
  let target : ℂ := ⟨0.5, source.im⟩
  let weight : ℝ := 1 / (1 + Real.exp (-d))
  source + weight • (target - source)

noncomputable def weight (op : TransitionOperator) (gs : List ComplexNodeGeometry) : ℝ :=
  1 / (1 + Real.exp (-op.distance_metric gs))

theorem weight_range (op : TransitionOperator) (gs : List ComplexNodeGeometry) :
    1/2 ≤ op.weight gs ∧ op.weight gs < 1 := by
  have hd := op.distance_metric_nonneg gs
  have hex : Real.exp (-op.distance_metric gs) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp := Real.exp_pos (-op.distance_metric gs)
  unfold weight
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

theorem apply_preserves_imaginary (op : TransitionOperator) (source : ℂ)
    (geometries : List ComplexNodeGeometry) :
    (op.apply source geometries).im = source.im := by
  change (source + op.weight geometries • ((⟨0.5, source.im⟩ : ℂ) - source)).im = source.im
  simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, sub_self, smul_zero, add_zero]

theorem apply_displacement (op : TransitionOperator) (source : ℂ)
    (gs : List ComplexNodeGeometry) :
    (op.apply source gs).re - 1/2 = (1-op.weight gs)*(source.re-1/2) := by
  change (source + op.weight gs • ((⟨0.5, source.im⟩ : ℂ) - source)).re - 1/2 = _
  simp only [Complex.add_re, Complex.sub_re, Complex.smul_re]
  ring

theorem apply_toward_critical_line (op : TransitionOperator) (source : ℂ)
    (geometries : List ComplexNodeGeometry) (h : geometries ≠ []) :
    let result := op.apply source geometries
    (source.re < 0.5 → source.re ≤ result.re ∧ result.re ≤ 0.5) ∧
    (0.5 < source.re → 0.5 ≤ result.re ∧ result.re ≤ source.re) := by
  dsimp
  have hw := op.weight_range geometries
  have he := op.apply_displacement source geometries
  constructor
  · intro h
    constructor <;> nlinarith
  · intro h
    constructor <;> nlinarith

theorem apply_contracts (op : TransitionOperator) (source : ℂ) (gs : List ComplexNodeGeometry) :
    |(op.apply source gs).re-1/2| ≤ (1/2:ℝ)*|source.re-1/2| := by
  have hw := op.weight_range gs
  rw [op.apply_displacement, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem apply_ne_line (op : TransitionOperator) (source : ℂ) (gs : List ComplexNodeGeometry)
    (h : source.re ≠ 1/2) : (op.apply source gs).re ≠ 1/2 := by
  intro he
  have hh := op.apply_displacement source gs
  rw [he, sub_self] at hh
  have hp := op.weight_range gs
  exact (mul_ne_zero (by linarith) (sub_ne_zero.mpr h)) hh.symm

/-- The exact sigmoid with an empty list has weight 1/2. -/
theorem weight_empty (op : TransitionOperator) : op.weight [] = 1/2 := by
  norm_num [weight, distance_metric]

/-- Actual zeta counterexample: the proposed transition sends the trivial zero
    -2 to -3/4, which is not a zero of zeta. -/
theorem trivial_zero_not_preserved (op : TransitionOperator) :
    riemannZeta (-2) = 0 ∧ riemannZeta (op.apply (-2) []) ≠ 0 := by
  have hzero : riemannZeta (-2 : ℂ) = 0 := by
    simpa using riemannZeta_neg_two_mul_nat_add_one 0
  refine ⟨hzero, ?_⟩
  intro hz
  have hr := op.apply_displacement (-2) []
  rw [op.weight_empty] at hr
  simp only [Complex.neg_re, Complex.re_ofNat] at hr
  have he : (op.apply (-2) []).re = -3/4 := by linarith
  obtain ⟨n, hn⟩ := ATK.ZetaSimetria.zero_trivial_de_re_nao_pos hz (by linarith)
  have hnr := congrArg Complex.re hn
  simp at hnr
  rw [he] at hnr
  have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  linarith

end TransitionOperator

structure DualZeroStates where
  geometry : ComplexNodeGeometry
  theta : ℝ

namespace DualZeroStates
def primary (d : DualZeroStates) : ℂ := d.geometry.s1
noncomputable def inverse (d : DualZeroStates) (N : ℕ) : ℂ :=
  let radial := -(N : ℝ) - 2
  ⟨radial * Real.cos d.theta, radial * Real.sin d.theta⟩

theorem primary_on_critical_line (d : DualZeroStates) : d.primary.re = 0.5 := rfl

theorem inverse_norm (d : DualZeroStates) (N : ℕ) : ‖d.inverse N‖ = (N:ℝ)+2 := by
  have hs : ‖d.inverse N‖^2 = ((N:ℝ)+2)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [inverse]
    have ht := Real.cos_sq_add_sin_sq d.theta
    linear_combination ((N:ℝ)+2)^2 * ht
  have hn : 0 ≤ (N:ℝ)+2 := by positivity
  nlinarith [norm_nonneg (d.inverse N)]

theorem inverse_magnitude_grows (d : DualZeroStates) (N M : ℕ) (h : N < M) :
    ‖d.inverse N‖ < ‖d.inverse M‖ := by
  rw [inverse_norm, inverse_norm]
  exact_mod_cast Nat.add_lt_add_right h 2

/-- Original unrestricted phase formula is false for theta=pi because arg is principal. -/
theorem inverse_phase_formula_refuted :
    ¬ ∀ (d : DualZeroStates) (N : ℕ), ∃ θ' : ℝ, θ' = d.theta ∧
      Complex.arg (d.inverse N) = θ'+Real.pi := by
  intro h
  let d : DualZeroStates := ⟨⟨0,1,by norm_num⟩,Real.pi⟩
  obtain ⟨θ',he,ha⟩ := h d 0
  have hp := Complex.arg_le_pi (d.inverse 0)
  change θ' = Real.pi at he
  linarith [Real.pi_pos]
theorem inverse_polar (d : DualZeroStates) (N : ℕ) :
    d.inverse N = (((N:ℝ)+2:ℝ):ℂ) *
      ((Real.cos (d.theta+Real.pi):ℂ) + (Real.sin (d.theta+Real.pi):ℂ)*Complex.I) := by
  apply Complex.ext <;> simp [inverse, Real.cos_add_pi, Real.sin_add_pi, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin] <;> ring

/-- Correct universal phase: the principal argument is interpreted modulo 2π. -/
theorem inverse_phase_mod (d : DualZeroStates) (N : ℕ) :
    Complex.arg (d.inverse N) = toIocMod Real.two_pi_pos (-Real.pi) (d.theta+Real.pi) := by
  rw [inverse_polar]
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.arg_mul_cos_add_sin_mul_I_eq_toIocMod (r := (N:ℝ)+2) (by positivity) _

/-- Exact necessary and sufficient correction for the historical unwrapped formula. -/
theorem inverse_phase_iff (d : DualZeroStates) (N : ℕ) :
    Complex.arg (d.inverse N) = d.theta+Real.pi ↔ -2*Real.pi < d.theta ∧ d.theta ≤ 0 := by
  constructor
  · intro h
    have ha := Complex.arg_mem_Ioc (d.inverse N)
    rw [h] at ha
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · rintro ⟨h1,h2⟩
    rw [inverse_polar]
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I (r := (N:ℝ)+2) (θ := d.theta+Real.pi) (by positivity) ⟨by linarith, by linarith⟩

end DualZeroStates

theorem triangle_inequality (g : ComplexNodeGeometry) :
    g.a_n + g.b ≥ g.Z_n := by
  have ha := g.a_pos
  have hb := g.b_pos
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg g.a_n) (sq_nonneg g.b))
  have hZ := g.Z_n_pos
  unfold ComplexNodeGeometry.Z_n at *
  nlinarith [mul_pos ha hb]

/-- Original dual-state growth theorem, exactly the displayed mathematical claim.
    Complex.abs has been migrated to norm in this Mathlib revision. -/
theorem dual_zeros_same_singularity (d : DualZeroStates) :
    ∀ ε > 0, ∃ N : ℕ,
      let scale_ratio := ‖d.inverse N‖ / ‖d.primary‖
      scale_ratio > 1/ε := by
  intro ε hε
  have hpri : d.primary ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    rw [d.primary_on_critical_line] at hh
    norm_num at hh
  have hp : 0 < ‖d.primary‖ := norm_pos_iff.mpr hpri
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε*‖d.primary‖)
  refine ⟨N, ?_⟩
  dsimp
  rw [d.inverse_norm]
  change 1/ε < ((N:ℝ)+2)/‖d.primary‖
  rw [lt_div_iff₀ hp]
  linarith

/-- Accurate comparison: the historical metric grows at least like the harmonic sum. -/
theorem Z_upper (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (ComplexNodeGeometry.mk n t ht).Z_n ≤ (2.5+t)*((n:ℝ)+1) := by
  have h := triangle_inequality ⟨n,t,ht⟩
  simp only [ComplexNodeGeometry.a_n, ComplexNodeGeometry.b] at h
  nlinarith [Nat.cast_nonneg (α:=ℝ) n, mul_nonneg (by linarith : 0 ≤ 1.5+t) (Nat.cast_nonneg (α:=ℝ) n)]

theorem metric_summand_lower (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (1/(2.5+t))*(1/((n:ℝ)+1)) ≤ 1/(ComplexNodeGeometry.mk n t ht).Z_n := by
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le (ComplexNodeGeometry.Z_n_pos _) (Z_upper t ht n)

/-- Divergence, not convergence, of the original distance series. -/
theorem distance_metric_diverges (t : ℝ) (ht : 0 < t) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, 1/(ComplexNodeGeometry.mk n t ht).Z_n)
      Filter.atTop Filter.atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hc : 0 < (1/(2.5+t):ℝ) := by positivity
  have hmul := Filter.Tendsto.const_mul_atTop hc h
  apply Filter.tendsto_atTop_mono _ hmul
  intro N
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => metric_summand_lower t ht n

/-- The squared inverse-distance series, unlike the historical series, is summable. -/
theorem metric_squared_summable (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℕ => (1/(ComplexNodeGeometry.mk n t ht).Z_n)^2) := by
  have hbase : Summable (fun n : ℕ => (1/((n:ℝ)+1))^2) := by
    have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))
    have h' := (summable_nat_add_iff 1).mpr h
    convert h' using 1
    funext n
    push_cast
    rw [div_pow, one_pow]
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hbase
  intro n
  have hZ : (n:ℝ)+1 ≤ (ComplexNodeGeometry.mk n t ht).Z_n := by
    have ha : (n:ℝ)+1 ≤ (ComplexNodeGeometry.mk n t ht).a_n := by
      unfold ComplexNodeGeometry.a_n
      linarith
    have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (ComplexNodeGeometry.mk n t ht).a_n)
      (sq_nonneg (ComplexNodeGeometry.mk n t ht).b))
    have hpos := ComplexNodeGeometry.Z_n_pos ⟨n,t,ht⟩
    have hapos := ComplexNodeGeometry.a_pos ⟨n,t,ht⟩
    change ((ComplexNodeGeometry.mk n t ht).Z_n)^2 = _ at hs
    have hb := sq_nonneg (ComplexNodeGeometry.mk n t ht).b
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hle := one_div_le_one_div_of_le (show 0 < (n:ℝ)+1 by positivity) hZ
  exact pow_le_pow_left₀ (by positivity [ComplexNodeGeometry.Z_n_pos ⟨n,t,ht⟩]) hle 2

/-- The historical fold is exactly the finite sum used in the divergence proof. -/
theorem metric_fold_range (t : ℝ) (ht : 0 < t) (N : ℕ) :
    (List.range N).foldl (fun acc n => acc+1/(ComplexNodeGeometry.mk n t ht).Z_n) 0 =
      ∑ n ∈ Finset.range N, 1/(ComplexNodeGeometry.mk n t ht).Z_n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, Finset.sum_range_succ]

/-- Explicit refutation of the historical convergence assertion after repairing
    its unbound t_pos identifier to the stated positive-frequency hypothesis. -/
theorem distance_metric_converges_refuted (t : ℝ) (ht : 0 < t) :
    ¬ ∃ L : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      |(List.range n).foldl (fun acc i => acc+1/(ComplexNodeGeometry.mk i t ht).Z_n) 0 - L| < ε := by
  rintro ⟨L, hL⟩
  obtain ⟨N,hN⟩ := hL 1 (by norm_num)
  have hd := Filter.tendsto_atTop.mp (distance_metric_diverges t ht) (L+2)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp hd
  have h1 := hN (max N M) (le_max_left _ _)
  rw [metric_fold_range] at h1
  have h2 := hM (max N M) (le_max_right _ _)
  have hab := le_abs_self ((∑ i ∈ Finset.range (max N M), 1/(ComplexNodeGeometry.mk i t ht).Z_n)-L)
  linarith

end Universe00.RHGeometry

#print axioms Universe00.RHGeometry.ComplexNodeGeometry.Z_n_pos
#print axioms Universe00.RHGeometry.ComplexNodeGeometry.phase_angle_bounded
#print axioms Universe00.RHGeometry.TransitionOperator.fold_distance
#print axioms Universe00.RHGeometry.TransitionOperator.distance_metric_nonneg
#print axioms Universe00.RHGeometry.TransitionOperator.distance_metric_pos
#print axioms Universe00.RHGeometry.TransitionOperator.weight_range
#print axioms Universe00.RHGeometry.TransitionOperator.apply_preserves_imaginary
#print axioms Universe00.RHGeometry.TransitionOperator.apply_displacement
#print axioms Universe00.RHGeometry.TransitionOperator.apply_toward_critical_line
#print axioms Universe00.RHGeometry.TransitionOperator.apply_contracts
#print axioms Universe00.RHGeometry.TransitionOperator.apply_ne_line
#print axioms Universe00.RHGeometry.DualZeroStates.inverse_norm
#print axioms Universe00.RHGeometry.DualZeroStates.inverse_magnitude_grows
#print axioms Universe00.RHGeometry.DualZeroStates.inverse_phase_formula_refuted
#print axioms Universe00.RHGeometry.triangle_inequality
#print axioms Universe00.RHGeometry.dual_zeros_same_singularity
#print axioms Universe00.RHGeometry.Z_upper
#print axioms Universe00.RHGeometry.metric_summand_lower
#print axioms Universe00.RHGeometry.distance_metric_diverges
#print axioms Universe00.RHGeometry.metric_squared_summable

#print axioms Universe00.RHGeometry.TransitionOperator.weight_empty
#print axioms Universe00.RHGeometry.TransitionOperator.trivial_zero_not_preserved
#print axioms Universe00.RHGeometry.metric_fold_range
#print axioms Universe00.RHGeometry.distance_metric_converges_refuted

#print axioms Universe00.RHGeometry.DualZeroStates.inverse_polar
#print axioms Universe00.RHGeometry.DualZeroStates.inverse_phase_mod
#print axioms Universe00.RHGeometry.DualZeroStates.inverse_phase_iff
