import ATK.BurnolZetaPhase20261231
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic

open Filter Topology MeasureTheory Set Complex
namespace ATK.BurnolLaplaceJetGram

noncomputable def moment (a : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ)^n * Complex.exp (a * (t : ℂ))

/-- Every polynomial order is integrable against a complex decaying exponential. -/
theorem moment_integrable {a : ℂ} (ha : a.re < 0) (n : ℕ) :
    IntegrableOn (moment a n) (Ioi 0) := by
  apply (integrable_norm_iff (by unfold moment; fun_prop)).mp
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p:=1) (s:=(n:ℝ)) (b:=-a.re) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num) (by linarith)
  have h' : IntegrableOn (fun t : ℝ => t^n * Real.exp (a.re*t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one,neg_mul,neg_neg] using h
  refine h'.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have hpos : 0<t := ht
  simp [moment,norm_mul,norm_pow,Complex.norm_exp,Complex.mul_re,abs_of_pos hpos]

theorem moment_tendsto_zero {a : ℂ} (ha : a.re < 0) (n : ℕ) :
    Tendsto (moment a n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (-a.re) (by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [moment,norm_mul,norm_pow,Complex.norm_exp,Complex.mul_re,abs_of_pos ht,
    Real.rpow_natCast]

/-- Exact integration by parts, retaining all orders. No contour shift
or assertion about zeros of zeta is used. -/
theorem moment_integral {a : ℂ} (ha : a.re < 0) (n : ℕ) :
    ∫ t : ℝ in Ioi 0, moment a n t = (n.factorial : ℂ) / (-a)^(n+1) := by
  have hne : a≠0 := by intro hz; simp [hz] at ha
  induction n with
  | zero =>
      simpa [moment,div_eq_mul_inv] using integral_exp_mul_complex_Ioi ha 0
  | succ n ih =>
      have hderiv (t : ℝ) : HasDerivAt (moment a (n+1))
          ((n+1:ℕ) * moment a n t + a * moment a (n+1) t) t := by
        unfold moment
        have h1 := Complex.ofRealCLM.hasDerivAt (x:=t)
        have hcast : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := h1
        have hp := (hcast.pow (n+1))
        have he := (hcast.const_mul a).cexp
        convert hp.mul he using 1 <;> push_cast <;> simp <;> ring
      have hi := (moment_integrable ha n).const_mul ((n+1:ℕ):ℂ)
      have hj := (moment_integrable ha (n+1)).const_mul a
      have hmain := integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t _ => hderiv t) (hi.add hj) (moment_tendsto_zero ha (n+1))
      rw [integral_add hi hj, integral_const_mul, integral_const_mul,ih] at hmain
      have hzero : moment a (n+1) 0 = 0 := by simp [moment]
      rw [hzero,sub_zero] at hmain
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      apply (mul_right_inj' hne).mp
      field_simp [hne] at hmain ⊢
      push_cast at hmain ⊢
      linear_combination hmain

/-- Normalized Laplace jets at heights γ and δ; coefficients preserve
the two independent derivative orders. -/
noncomputable def gram (ε γ δ : ℝ) (i j : ℕ) : ℂ :=
  ((2*ε : ℝ):ℂ)^(i+j+1) / ((i.factorial:ℂ)*(j.factorial:ℂ)) *
    ∫ t : ℝ in Ioi 0,
      moment (-((2*ε:ℝ):ℂ) + ((γ-δ:ℝ):ℂ)*I) (i+j) t

theorem gram_exact {ε : ℝ} (hε : 0<ε) (γ δ : ℝ) (i j : ℕ) :
    gram ε γ δ i j =
      ((i+j).factorial:ℂ) / ((i.factorial:ℂ)*(j.factorial:ℂ)) *
      (((2*ε:ℝ):ℂ) / (((2*ε:ℝ):ℂ)-((γ-δ:ℝ):ℂ)*I))^(i+j+1) := by
  have ha : (-((2*ε:ℝ):ℂ) + ((γ-δ:ℝ):ℂ)*I).re < 0 := by simp; linarith
  unfold gram
  rw [moment_integral ha,div_pow,neg_add_rev,neg_neg]
  ring

/-- Same-height block is independent of the regulator and preserves every
cross multiplicity. It is a Pascal Gram matrix, not the identity. -/
theorem gram_same_height {ε : ℝ} (hε : 0<ε) (γ : ℝ) (i j : ℕ) :
    gram ε γ γ i j = ((i+j).factorial:ℂ) / ((i.factorial:ℂ)*(j.factorial:ℂ)) := by
  rw [gram_exact hε]
  simp [hε.ne']

/-- Distinct heights become orthogonal in the normalized Gram limit,
with derivative orders held exact. -/
theorem gram_distinct_height_limit (γ δ : ℝ) (hne : γ≠δ) (i j : ℕ)
    (e : ℕ → ℝ) (hepos : ∀ n, 0<e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => gram (e n) γ δ i j) atTop (𝓝 0) := by
  have hnum : Tendsto (fun n => ((2*e n:ℝ):ℂ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => 2*e n) atTop (𝓝 0) := by simpa using he.const_mul 2
    have h := (Complex.continuous_ofReal.tendsto 0).comp h2
    simpa [Function.comp_def] using h
  have hden := hnum.sub_const (((γ-δ:ℝ):ℂ)*I)
  have hn : (0 : ℂ) - ((γ-δ:ℝ):ℂ)*I ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    exact hne (by linarith)
  have hq := hnum.div hden hn
  have hp := (hq.pow (i+j+1)).const_mul
    (((i+j).factorial:ℂ) / ((i.factorial:ℂ)*(j.factorial:ℂ)))
  simp only [zero_div,zero_pow (by omega : i+j+1≠0),mul_zero] at hp
  apply hp.congr
  intro n
  rw [gram_exact (hepos n)]
  rfl

/-- Multiplying two scalar spectral kernels by the actual unit zeta phase
preserves their pointwise Hermitian product exactly. -/
theorem zeta_phase_preserves_pair (γ y : ℝ) (x z : ℂ) :
    (ATK.BurnolZetaPhase.onLine γ y*x) * star (ATK.BurnolZetaPhase.onLine γ y*z)
      = x*star z := by
  let V := ATK.BurnolZetaPhase.onLine γ y
  have hu : ‖V‖ = 1 := ATK.BurnolZetaPhase.onLine_unit γ y
  have hv : V * star V = 1 := by
    change V * starRingEnd ℂ V = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    norm_num
  change (V*x) * star (V*z) = _
  rw [star_mul]
  calc _ = (V*star V)*(x*star z) := by ring
       _ = _ := by rw [hv,one_mul]

#print axioms moment_integrable
#print axioms moment_tendsto_zero
#print axioms moment_integral
#print axioms gram_exact
#print axioms gram_same_height
#print axioms gram_distinct_height_limit
#print axioms zeta_phase_preserves_pair

/-- Actual normalized time-domain jet, whose Hermitian Gram is gram.
The sqrt factor is checked rather than silently represented by a limit. -/
noncomputable def timeJet (ε γ : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  ((Real.sqrt (2*ε):ℝ):ℂ) * (((2*ε:ℝ):ℂ)^i / (i.factorial:ℂ)) *
  moment (-((ε:ℝ):ℂ) + (γ:ℂ)*I) i t

theorem timeJet_product {ε : ℝ} (hε : 0<ε) (γ δ : ℝ) (i j : ℕ) (t : ℝ) :
    timeJet ε γ i t * starRingEnd ℂ (timeJet ε δ j t) =
      (((2*ε:ℝ):ℂ)^(i+j+1) / ((i.factorial:ℂ)*(j.factorial:ℂ))) *
      moment (-((2*ε:ℝ):ℂ)+((γ-δ:ℝ):ℂ)*I) (i+j) t := by
  have hs : (((Real.sqrt (2*ε):ℝ):ℂ))^2 = ((2*ε:ℝ):ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0≤2*ε by positivity)
  have hfi : (i.factorial:ℂ)≠0 := by exact_mod_cast i.factorial_ne_zero
  have hfj : (j.factorial:ℂ)≠0 := by exact_mod_cast j.factorial_ne_zero
  unfold timeJet moment
  simp only [map_mul,map_div₀,map_pow,map_add,map_neg,Complex.conj_ofReal,Complex.conj_I,
    map_natCast,←Complex.exp_conj]
  -- combine exponential factors without separating their phases
  rw [← show (-((ε:ℝ):ℂ)+(γ:ℂ)*I)*(t:ℂ) +
      (-((ε:ℝ):ℂ)+(δ:ℂ)*(-I))*(t:ℂ) =
      (-((2*ε:ℝ):ℂ)+((γ-δ:ℝ):ℂ)*I)*(t:ℂ) by push_cast; ring,Complex.exp_add]
  simp only [pow_succ,pow_add]
  field_simp [hfi,hfj]
  rw [←hs]
  ring

theorem timeJet_gram {ε : ℝ} (hε : 0<ε) (γ δ : ℝ) (i j : ℕ) :
    (∫ t : ℝ in Ioi 0, timeJet ε γ i t * starRingEnd ℂ (timeJet ε δ j t)) =
      gram ε γ δ i j := by
  simp_rw [timeJet_product hε]
  rw [integral_const_mul]
  rfl

#print axioms timeJet_product
#print axioms timeJet_gram
end ATK.BurnolLaplaceJetGram
