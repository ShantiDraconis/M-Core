import ATK.LURNI
import ATK.BSDContinuationBound
import ATK.BSDCoefLider

namespace ATK.BSDRefinedFiniteForced

open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base

theorem finiteSha_of_exact_leading_coefficient (E : WeierstrassCurve ℚ)
    (Lc : LFunctionContinued E)
    (h : coefLider Lc = ((periodo E * regulador E * tamagawa E * Nat.card (sha E) /
      (ordemTorsao E : ℝ) ^ 2 : ℝ) : ℂ)) :
    Finite (sha E) := by
  have hn := ATK.BSDCoefLider.coefLider_ne_zero Lc
    (ATK.BSDContinuationBound.finite_order_of_continuation Lc.continuacao)
  by_contra hf
  letI : Infinite (sha E) := not_finite_iff_infinite.mp hf
  have hz : Nat.card (sha E) = 0 := Nat.card_eq_zero_of_infinite
  rw [hz] at h
  norm_num at h
  exact hn h

theorem formula_iff_exact_leading_coefficient (E : WeierstrassCurve ℚ) :
    FormulaRefinada E ↔ ∃ Lc : LFunctionContinued E,
      coefLider Lc = ((periodo E * regulador E * tamagawa E * Nat.card (sha E) /
      (ordemTorsao E : ℝ) ^ 2 : ℝ) : ℂ) := by
  constructor
  · exact And.right
  · rintro ⟨Lc,h⟩
    exact ⟨finiteSha_of_exact_leading_coefficient E Lc h, Lc,h⟩

/-- Only the exact leading-coefficient identity and entire continuation
remain as independent data; finiteness of Sha is forced. -/
def ExactLeadingCoefficientGlobal : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ Lc : LFunctionContinued E,
      coefLider Lc = ((periodo E * regulador E * tamagawa E * Nat.card (sha E) /
        (ordemTorsao E : ℝ) ^ 2 : ℝ) : ℂ)

theorem refinedOpen_iff_exact_global :
    ATK.Conditional.BSD.RefinedOpen modeloCompleto ↔ ExactLeadingCoefficientGlobal := by
  rw [refinedOpen_iff]
  constructor
  · intro h E hE
    exact (formula_iff_exact_leading_coefficient E).mp (h E hE)
  · intro h E hE
    exact (formula_iff_exact_leading_coefficient E).mpr (h E hE)

end ATK.BSDRefinedFiniteForced

#print axioms ATK.BSDRefinedFiniteForced.finiteSha_of_exact_leading_coefficient
#print axioms ATK.BSDRefinedFiniteForced.formula_iff_exact_leading_coefficient

#print axioms ATK.BSDRefinedFiniteForced.refinedOpen_iff_exact_global

open Complex Filter Topology
namespace ATK.BSDRefinedFiniteForced
open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base ATK.LigacaoBSD
set_option maxHeartbeats 4000000
local notation "conj" => starRingEnd ℂ

/-- Reflection in the real axis preserves the complex derivative, conjugating
its value. The proof retains the full punctured-neighborhood slope. -/
theorem reflected_hasDerivAt {f : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt f d z) :
    HasDerivAt (fun w => conj (f (conj w))) (conj d) (conj z) := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have hm : Tendsto conj (𝓝[≠] conj z) (𝓝[≠] z) := by
    have hh := conjCLE.toHomeomorph.map_punctured_nhds_eq (conj z)
    change Filter.map conj (𝓝[≠] conj z) = 𝓝[≠] conj (conj z) at hh
    rw [conj_conj] at hh
    exact hh.le
  have ht := (continuous_conj.tendsto d).comp (h.comp hm)
  convert ht using 1
  ext w
  simp [Function.comp_def,slope_def_field,map_div₀,map_sub]

/-- The actual Dirichlet coefficients of any rational Weierstrass curve are
integers, hence its complex L-series obeys exact conjugation symmetry. -/
theorem lSeries_conjugate (E : WeierstrassCurve ℚ) (s : ℂ) :
    conj (E.LSeries s) = E.LSeries (conj s) := by
  unfold WeierstrassCurve.LSeries LSeries
  rw [conj_tsum]
  apply tsum_congr
  intro n
  by_cases h0 : n=0
  · simp [LSeries.term,h0]
  · have harg : (n : ℂ).arg ≠ Real.pi := by
      rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
      exact Real.pi_pos.ne
    have hp : conj ((n : ℂ)^s) = (n : ℂ)^(conj s) := by
      rw [Complex.cpow_conj _ _ harg,Complex.conj_natCast]
    simp [LSeries.term,h0,map_div₀,hp]

/-- Entire continuation has the same reflection symmetry by the original
identity theorem: this is not an additional modularity hypothesis. -/
theorem continuation_conjugate {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : Continuacao E F) (z : ℂ) : F (conj z) = conj (F z) := by
  let G : ℂ → ℂ := fun w => conj (F (conj w))
  have hG : Continuacao E G := by
    constructor
    · intro w
      have h := reflected_hasDerivAt (hF.1 (conj w)).hasDerivAt
      rw [conj_conj] at h
      exact h.differentiableAt
    · intro w hw
      have hc : 3/2 < (conj w).re := by simpa only [conj_re] using hw
      change conj (F (conj w)) = _
      rw [hF.2 _ hc,lSeries_conjugate,conj_conj]
  have eq := congrFun (continuacao_unica hF hG) (conj z)
  simpa only [G,conj_conj] using eq

theorem deriv_conjugate {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hs : ∀ z : ℂ, F (conj z) = conj (F z)) (z : ℂ) :
    deriv F (conj z) = conj (deriv F z) := by
  have h := reflected_hasDerivAt (hF z).hasDerivAt
  have heq : (fun w => conj (F (conj w))) = F := by
    funext w; rw [hs,conj_conj]
  rw [heq] at h
  exact h.deriv

theorem iteratedDeriv_conjugate {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hs : ∀ z : ℂ, F (conj z) = conj (F z)) (n : ℕ) (z : ℂ) :
    iteratedDeriv n F (conj z) = conj (iteratedDeriv n F z) := by
  induction n generalizing z with
  | zero => simpa only [iteratedDeriv_zero] using hs z
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact deriv_conjugate (hF.contDiff.differentiable_iteratedDeriv n (by simp : (n : WithTop ℕ∞) < ⊤)) ih z

theorem coefficient_is_real {E : WeierstrassCurve ℚ}
    (Lc : LFunctionContinued E) : (coefLider Lc).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have h := iteratedDeriv_conjugate Lc.entire (continuation_conjugate Lc.continuacao) (ordem Lc) 1
  simp only [map_one] at h
  unfold coefLider
  rw [map_div₀,←h,Complex.conj_natCast]
  -- exact complex projection, not a replacement of the structured coefficient.

theorem coefficient_real_nonzero {E : WeierstrassCurve ℚ}
    (Lc : LFunctionContinued E) : (coefLider Lc).re ≠ 0 := by
  intro hz
  apply ATK.BSDCoefLider.coefLider_ne_zero Lc
    (ATK.BSDContinuationBound.finite_order_of_continuation Lc.continuacao)
  apply Complex.ext <;> simp [hz,coefficient_is_real Lc]

#print axioms reflected_hasDerivAt
#print axioms lSeries_conjugate
#print axioms continuation_conjugate
#print axioms deriv_conjugate
#print axioms iteratedDeriv_conjugate
#print axioms coefficient_is_real
#print axioms coefficient_real_nonzero
end ATK.BSDRefinedFiniteForced

open Complex Filter Topology MeasureTheory Set
namespace ATK.BSDRefinedFiniteForced
open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base ATK.LigacaoBSD
set_option maxHeartbeats 4000000

theorem periodModel_nonneg (E : WeierstrassCurve ℚ) : 0 ≤ periodoModelo E := by
  unfold periodoModelo
  exact integral_nonneg (fun x => div_nonneg (by norm_num) (Real.sqrt_nonneg _))

theorem period_nonneg (E : WeierstrassCurve ℚ) : 0 ≤ periodo E := by
  classical
  unfold periodo
  split
  · exact periodModel_nonneg _
  · exact le_rfl

theorem regulator_nonneg (E : WeierstrassCurve ℚ) : 0 ≤ regulador E := by
  classical
  unfold regulador reguladorN
  split
  · exact abs_nonneg _
  · exact le_rfl

/-- A genuine positive part of the real cubic always exists, with a concrete
bound directly in terms of its coefficients. -/
theorem realCubic_positive_at_bound (E : WeierstrassCurve ℚ) :
    let x := 1 + |(E.b₂ : ℝ)| + 2*|(E.b₄ : ℝ)| + |(E.b₆ : ℝ)|
    0 < gR E x := by
  dsimp only
  let x : ℝ := 1 + |(E.b₂ : ℝ)| + 2*|(E.b₄ : ℝ)| + |(E.b₆ : ℝ)|
  change 0 < gR E x
  have hx : 1 ≤ x := by dsimp [x]; linarith [abs_nonneg (E.b₂ : ℝ),abs_nonneg (E.b₄ : ℝ),abs_nonneg (E.b₆ : ℝ)]
  have hx0 : 0 < x := by linarith
  have hx2 : x ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0.le]
  have h1 := mul_le_mul_of_nonneg_right (neg_abs_le (E.b₂ : ℝ)) (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right (neg_abs_le (E.b₄ : ℝ)) hx0.le
  have h2' := mul_le_mul_of_nonneg_left hx2 (abs_nonneg (E.b₄ : ℝ))
  have h3 := neg_abs_le (E.b₆ : ℝ)
  have h3' := mul_le_mul_of_nonneg_left (show 1≤x^2 by nlinarith) (abs_nonneg (E.b₆ : ℝ))
  have hsum : 0 < (4*x-|((E.b₂ : ℝ))|-2*|(E.b₄ : ℝ)|-|(E.b₆ : ℝ)|)*x^2 := by
    apply mul_pos _ (sq_pos_of_pos hx0)
    dsimp [x]
    linarith [abs_nonneg (E.b₂ : ℝ),abs_nonneg (E.b₄ : ℝ),abs_nonneg (E.b₆ : ℝ)]
  unfold gR
  nlinarith [h1,h2,h2',h3,h3',hsum]

/-- The actual period integral cannot be a zero scalar when it is integrable:
the positive cubic region has an open interval of strictly positive density. -/
theorem periodModel_pos_iff_integrable (E : WeierstrassCurve ℚ) :
    0 < periodoModelo E ↔
      IntegrableOn (fun x : ℝ => 2 / Real.sqrt (gR E x)) {x | 0 < gR E x} := by
  let S : Set ℝ := {x | 0 < gR E x}
  let f : ℝ → ℝ := fun x => 2/Real.sqrt (gR E x)
  change 0 < ∫ x in S, f x ↔ Integrable f (volume.restrict S)
  constructor
  · intro h
    by_contra hn
    rw [integral_undef hn] at h
    exact lt_irrefl _ h
  · intro h
    have hcont : Continuous (gR E) := by unfold gR; fun_prop
    have hopen : IsOpen S := isOpen_lt continuous_const hcont
    have hne : S.Nonempty := ⟨_,realCubic_positive_at_bound E⟩
    have hpos : 0 < volume S := hopen.measure_pos volume hne
    have hsub : S ⊆ Function.support f := by
      intro x hx
      apply Function.mem_support.mpr
      exact (div_pos (by norm_num) (Real.sqrt_pos.mpr hx)).ne'
    apply (integral_pos_iff_support_of_nonneg (fun x => div_nonneg (by norm_num) (Real.sqrt_nonneg _)) h).mpr
    have hm : 0 < (volume.restrict S) S := by
      rw [Measure.restrict_apply hopen.measurableSet,inter_self]
      exact hpos
    exact lt_of_lt_of_le hm (measure_mono hsub)

/-- Nonzero period is genuine evidence for the chosen minimal model and its
integrability; the totalized zero branch cannot pass this test. -/
theorem period_pos_has_integrable_minimal (E : WeierstrassCurve ℚ)
    (h : 0 < periodo E) :
    ∃ C : WeierstrassCurve.VariableChange ℚ, MinimalGlobal (C • E) ∧
      IntegrableOn (fun x : ℝ => 2/Real.sqrt (gR (C • E) x))
        {x | 0 < gR (C • E) x} := by
  classical
  unfold periodo at h
  split at h
  · rename_i he
    exact ⟨he.choose,he.choose_spec,(periodModel_pos_iff_integrable _).mp h⟩
  · exact False.elim (lt_irrefl _ h)

/-- The real arithmetic product keeps the integral period, regulator, local
Tamagawa product, and Sha cardinal as separate factors. -/
noncomputable def realArithmeticProduct (E : WeierstrassCurve ℚ) : ℝ :=
    periodo E * regulador E * tamagawa E * Nat.card (sha E)

theorem realArithmeticProduct_nonneg (E : WeierstrassCurve ℚ) :
    0 ≤ realArithmeticProduct E := by
  unfold realArithmeticProduct
  exact mul_nonneg (mul_nonneg (mul_nonneg (period_nonneg _) (regulator_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- The exact coefficient equation is equivalent to a real cross-product
identity with positive torsion-square; the imaginary component is proved zero
for every entire continuation, not discarded by convention. -/
theorem coefficient_iff_crossProduct {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (Lc : LFunctionContinued E) :
    coefLider Lc = ((realArithmeticProduct E / (ordemTorsao E : ℝ)^2 : ℝ) : ℂ) ↔
      (coefLider Lc).re * (ordemTorsao E : ℝ)^2 = realArithmeticProduct E := by
  let _ := hE
  have ht : (0:ℝ) < (ordemTorsao E : ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (ordemTorsao_pos E))
  constructor
  · intro h
    rw [h,Complex.ofReal_re,div_mul_cancel₀ _ ht.ne']
  · intro h
    apply Complex.ext
    · rw [Complex.ofReal_re]
      exact (eq_div_iff ht.ne').mpr h
    · rw [Complex.ofReal_im,coefficient_is_real Lc]

/-- The original O7 formula requires no separate finite-Sha, imaginary-part
or denominator obligations once this exact real cross-product is supplied. -/
theorem formula_iff_realCrossProduct (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    FormulaRefinada E ↔ ∃ Lc : LFunctionContinued E,
      (coefLider Lc).re * (ordemTorsao E : ℝ)^2 = realArithmeticProduct E := by
  rw [formula_iff_exact_leading_coefficient]
  exact exists_congr fun Lc => coefficient_iff_crossProduct hE Lc

/-- The cross-product equality forces all genuine factors to be positive.
No division by an unproved period or regulator is permitted. -/
theorem crossProduct_positive_factors {E : WeierstrassCurve ℚ} (hE : E.IsElliptic)
    (Lc : LFunctionContinued E)
    (h : (coefLider Lc).re * (ordemTorsao E : ℝ)^2 = realArithmeticProduct E) :
    0 < (coefLider Lc).re ∧ 0 < periodo E ∧ 0 < regulador E ∧
      0 < tamagawa E ∧ 0 < Nat.card (sha E) := by
  let _ := hE
  have ht : (0:ℝ) < (ordemTorsao E : ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (ordemTorsao_pos E))
  have hp := realArithmeticProduct_nonneg E
  have hc : 0 < (coefLider Lc).re := by
    apply lt_of_le_of_ne _ (coefficient_real_nonzero Lc).symm
    rw [←h] at hp
    exact nonneg_of_mul_nonneg_left hp ht
  have hprod : 0 < realArithmeticProduct E := by rw [←h]; exact mul_pos hc ht
  unfold realArithmeticProduct at hprod
  have hn := mul_ne_zero_iff.mp hprod.ne'
  have hn' := mul_ne_zero_iff.mp hn.1
  have hn'' := mul_ne_zero_iff.mp hn'.1
  exact ⟨hc,lt_of_le_of_ne (period_nonneg _) hn''.1.symm,
    lt_of_le_of_ne (regulator_nonneg _) hn''.2.symm,
    Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hn'.2),
    Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hn.2)⟩

def ExactRealCrossProductGlobal : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ Lc : LFunctionContinued E,
    (coefLider Lc).re * (ordemTorsao E : ℝ)^2 = realArithmeticProduct E

theorem refinedOpen_iff_real_crossProduct_global :
    ATK.Conditional.BSD.RefinedOpen modeloCompleto ↔ ExactRealCrossProductGlobal := by
  rw [refinedOpen_iff]
  constructor
  · intro h E hE
    exact (formula_iff_realCrossProduct E hE).mp (h E hE)
  · intro h E hE
    exact (formula_iff_realCrossProduct E hE).mpr (h E hE)

#print axioms periodModel_nonneg
#print axioms period_nonneg
#print axioms regulator_nonneg
#print axioms realCubic_positive_at_bound
#print axioms periodModel_pos_iff_integrable
#print axioms period_pos_has_integrable_minimal
#print axioms realArithmeticProduct
#print axioms realArithmeticProduct_nonneg
#print axioms coefficient_iff_crossProduct
#print axioms formula_iff_realCrossProduct
#print axioms crossProduct_positive_factors
#print axioms ExactRealCrossProductGlobal
#print axioms refinedOpen_iff_real_crossProduct_global
end ATK.BSDRefinedFiniteForced

open Complex Filter Topology MeasureTheory Set
namespace ATK.BSDRefinedFiniteForced
open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base ATK.LigacaoBSD
set_option maxHeartbeats 4000000

noncomputable def periodCutoff (E : WeierstrassCurve ℚ) : ℝ :=
  1 + |(E.b₂ : ℝ)| + 2*|(E.b₄ : ℝ)| + |(E.b₆ : ℝ)|

theorem periodCutoff_ge_one (E : WeierstrassCurve ℚ) : 1 ≤ periodCutoff E := by
  unfold periodCutoff
  linarith [abs_nonneg (E.b₂ : ℝ),abs_nonneg (E.b₄ : ℝ),abs_nonneg (E.b₆ : ℝ)]

theorem cubic_tail_lower (E : WeierstrassCurve ℚ) {x : ℝ} (hx : periodCutoff E ≤ x) :
    x^3 ≤ gR E x := by
  have hx1 := le_trans (periodCutoff_ge_one E) hx
  have hx0 : 0 < x := by linarith
  have hx2 : x ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) hx0.le]
  have h1 := mul_le_mul_of_nonneg_right (neg_abs_le (E.b₂ : ℝ)) (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right (neg_abs_le (E.b₄ : ℝ)) hx0.le
  have h2' := mul_le_mul_of_nonneg_left hx2 (abs_nonneg (E.b₄ : ℝ))
  have h3 := neg_abs_le (E.b₆ : ℝ)
  have h3' := mul_le_mul_of_nonneg_left (show 1≤x^2 by nlinarith) (abs_nonneg (E.b₆ : ℝ))
  have hsum : 0 ≤ (3*x-|(E.b₂ : ℝ)|-2*|(E.b₄ : ℝ)|-|(E.b₆ : ℝ)|)*x^2 := by
    apply mul_nonneg _ (sq_nonneg x)
    unfold periodCutoff at hx
    linarith
  unfold gR
  nlinarith [h1,h2,h2',h3,h3',hsum]

theorem cubic_negative_tail_upper (E : WeierstrassCurve ℚ) {x : ℝ} (hx : x ≤ -periodCutoff E) :
    gR E x ≤ x^3 := by
  let y := -x
  have hy : periodCutoff E ≤ y := by dsimp [y]; linarith
  have hy1 := le_trans (periodCutoff_ge_one E) hy
  have hy0 : 0 < y := by linarith
  have hy2 : y ≤ y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy1) hy0.le]
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (E.b₂ : ℝ)) (sq_nonneg y)
  have h2 := mul_le_mul_of_nonneg_right (neg_abs_le (E.b₄ : ℝ)) hy0.le
  have h2' := mul_le_mul_of_nonneg_left hy2 (abs_nonneg (E.b₄ : ℝ))
  have h3 := le_abs_self (E.b₆ : ℝ)
  have h3' := mul_le_mul_of_nonneg_left (show 1≤y^2 by nlinarith) (abs_nonneg (E.b₆ : ℝ))
  have hsum : 0 ≤ (3*y-|(E.b₂ : ℝ)|-2*|(E.b₄ : ℝ)|-|(E.b₆ : ℝ)|)*y^2 := by
    apply mul_nonneg _ (sq_nonneg y)
    unfold periodCutoff at hy
    linarith
  have hxy : x = -y := by simp [y]
  rw [hxy]
  unfold gR
  nlinarith [h1,h2,h2',h3,h3',hsum]

theorem periodDensity_tail_bound (E : WeierstrassCurve ℚ) {x : ℝ} (hx : periodCutoff E ≤ x) :
    2/Real.sqrt (gR E x) ≤ 2*x^(-3/2 : ℝ) := by
  have hpos : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (periodCutoff_ge_one E) hx)
  have hroot : Real.sqrt (x^3) = x^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast x 3,←Real.rpow_mul hpos.le]
    norm_num
  calc
    2/Real.sqrt (gR E x) ≤ 2/Real.sqrt (x^3) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (pow_pos hpos _))
        (Real.sqrt_le_sqrt (cubic_tail_lower E hx))
    _ = 2*x^(-3/2 : ℝ) := by rw [hroot,show (-3/2:ℝ)=-(3/2) by ring,Real.rpow_neg hpos.le,div_eq_mul_inv]

theorem periodDensity_integrable_tail (E : WeierstrassCurve ℚ) {B : ℝ}
    (hB : periodCutoff E ≤ B) :
    IntegrableOn (fun x : ℝ => 2/Real.sqrt (gR E x)) (Ioi B) := by
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_trans (periodCutoff_ge_one E) hB)
  have hi := (integrableOn_Ioi_rpow_of_lt (a:=(-3/2:ℝ)) (by norm_num) hb).const_mul 2
  apply hi.mono'
  · have hg : Continuous (gR E) := by unfold gR; fun_prop
    exact (measurable_const.div (Real.continuous_sqrt.measurable.comp hg.measurable)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi B)] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    exact periodDensity_tail_bound E (le_trans hB hx.le)

theorem periodIntegral_tail_bound (E : WeierstrassCurve ℚ) {B : ℝ}
    (hB : periodCutoff E ≤ B) :
    0 ≤ (∫ x in Ioi B, 2/Real.sqrt (gR E x)) ∧
      (∫ x in Ioi B, 2/Real.sqrt (gR E x)) ≤ 4/Real.sqrt B := by
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_trans (periodCutoff_ge_one E) hB)
  refine ⟨integral_nonneg (fun x => div_nonneg (by norm_num) (Real.sqrt_nonneg _)),?_⟩
  calc
    (∫ x in Ioi B, 2/Real.sqrt (gR E x)) ≤ ∫ x in Ioi B, 2*x^(-3/2:ℝ) := by
      apply setIntegral_mono_on (periodDensity_integrable_tail E hB)
        ((integrableOn_Ioi_rpow_of_lt (a:=(-3/2:ℝ)) (by norm_num) hb).const_mul 2) measurableSet_Ioi
      intro x hx
      exact periodDensity_tail_bound E (le_trans hB hx.le)
    _ = 4/Real.sqrt B := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ)< -1) hb]
      rw [show (-3/2:ℝ)+1 = -(1/2) by ring,Real.rpow_neg hb.le,←Real.sqrt_eq_rpow]
      ring

/-- Only the compact positive part of the cubic can carry an integrability
obstruction; the period's infinite tail has been discharged with an exact bound. -/
theorem periodModel_integrable_iff_compact (E : WeierstrassCurve ℚ) :
    IntegrableOn (fun x : ℝ => 2/Real.sqrt (gR E x)) {x | 0 < gR E x} ↔
      IntegrableOn (fun x : ℝ => 2/Real.sqrt (gR E x))
        ({x | 0 < gR E x} ∩ Icc (-periodCutoff E) (periodCutoff E)) := by
  let S : Set ℝ := {x | 0 < gR E x}
  let K := S ∩ Icc (-periodCutoff E) (periodCutoff E)
  have heq : S=K∪Ioi (periodCutoff E) := by
    ext x
    constructor
    · intro hx
      by_cases ht : periodCutoff E < x
      · exact Or.inr ht
      · left
        refine ⟨hx,?_,le_of_not_gt ht⟩
        by_contra hn
        have hh := cubic_negative_tail_upper E (le_of_not_ge hn)
        have hxneg : x<0 := by
          have := periodCutoff_ge_one E
          linarith
        have hg : 0 < gR E x := hx
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hxneg.le (sq_nonneg x)]
    · rintro (hx|hx)
      · exact hx.1
      · have hpos : 0<x := lt_of_lt_of_le zero_lt_one (le_trans (periodCutoff_ge_one E) hx.le)
        exact lt_of_lt_of_le (pow_pos hpos 3) (cubic_tail_lower E hx.le)
  change IntegrableOn _ S ↔ IntegrableOn _ K
  rw [heq,integrableOn_union]
  exact and_iff_left (periodDensity_integrable_tail E le_rfl)

#print axioms periodCutoff
#print axioms periodCutoff_ge_one
#print axioms cubic_tail_lower
#print axioms cubic_negative_tail_upper
#print axioms periodDensity_tail_bound
#print axioms periodDensity_integrable_tail
#print axioms periodIntegral_tail_bound
#print axioms periodModel_integrable_iff_compact
end ATK.BSDRefinedFiniteForced

open Complex Filter Topology MeasureTheory Set
namespace ATK.BSDRefinedFiniteForced
open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base ATK.LigacaoBSD
set_option maxHeartbeats 4000000

noncomputable def cubicQuotient (E : WeierstrassCurve ℚ) (r x : ℝ) : ℝ :=
  4*x^2 + (4*r+(E.b₂ : ℝ))*x + 4*r^2+(E.b₂ : ℝ)*r+2*(E.b₄ : ℝ)

theorem cubic_factor_at_root (E : WeierstrassCurve ℚ) {r : ℝ} (hr : gR E r=0) (x : ℝ) :
    gR E x = (x-r)*cubicQuotient E r x := by
  unfold gR at hr ⊢
  unfold cubicQuotient
  linarith [show (x-r)*(4*x^2+(4*r+(E.b₂ : ℝ))*x+4*r^2+(E.b₂ : ℝ)*r+2*(E.b₄ : ℝ)) =
    4*x^3+(E.b₂ : ℝ)*x^2+2*(E.b₄ : ℝ)*x-(4*r^3+(E.b₂ : ℝ)*r^2+2*(E.b₄ : ℝ)*r) by ring]

/-- Nonsingularity of the actual elliptic curve rules out repeated roots
in its real completed-square cubic. -/
theorem cubicQuotient_ne_zero_at_root (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    {r : ℝ} (hr : gR E r=0) : cubicQuotient E r r ≠ 0 := by
  intro hq
  let b : ℝ := E.b₂
  let c : ℝ := E.b₄
  let d : ℝ := E.b₆
  let e : ℝ := E.b₈
  have hrel : 4*e = b*d-c^2 := by
    dsimp [b,c,d,e]
    exact_mod_cast E.b_relation
  have hΔ : (E.Δ : ℝ) = -b^2*e-8*c^3-27*d^2+9*b*c*d := by
    unfold WeierstrassCurve.Δ
    dsimp [b,c,d,e]
    push_cast
    ring
  have hc : c = -6*r^2-b*r := by
    change 4*r^2+(4*r+b)*r+4*r^2+b*r+2*c=0 at hq
    linarith
  have hd : d = 8*r^3+b*r^2 := by
    change 4*r^3+b*r^2+2*c*r+d=0 at hr
    rw [hc] at hr
    linarith
  have he : e = (b*d-c^2)/4 := by linarith [hrel]
  rw [he,hc,hd] at hΔ
  have hz : (E.Δ : ℝ)=0 := hΔ.trans (by ring)
  exact ((WeierstrassCurve.isElliptic_iff E).mp hE).ne_zero (by exact_mod_cast hz)

/-- The square-root singularity at a finite point is integrable, including
both oriented sides of the root. -/
theorem abs_sub_rpow_integrable_interval (r D : ℝ) (hD : 0<D) :
    IntervalIntegrable (fun x : ℝ => |x-r|^(-1/2:ℝ)) volume (r-D) (r+D) := by
  have hi : IntervalIntegrable (fun x : ℝ => x^(-1/2:ℝ)) volume 0 D :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hleft : IntervalIntegrable (fun x : ℝ => (r-x)^(-1/2:ℝ)) volume (r-D) r := by
    simpa only [sub_zero] using (hi.comp_sub_left r).symm
  have hright : IntervalIntegrable (fun x : ℝ => (x-r)^(-1/2:ℝ)) volume r (r+D) := by
    simpa only [zero_add,add_comm D r] using hi.comp_sub_right r
  have hleft' : IntervalIntegrable (fun x : ℝ => |x-r|^(-1/2:ℝ)) volume (r-D) r := by
    refine hleft.congr ?_
    intro x hx
    rw [uIoc_of_le (by linarith : r-D≤r)] at hx
    change (r-x)^(-1/2:ℝ) = |x-r|^(-1/2:ℝ)
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub]
  have hright' : IntervalIntegrable (fun x : ℝ => |x-r|^(-1/2:ℝ)) volume r (r+D) := by
    refine hright.congr ?_
    intro x hx
    rw [uIoc_of_le (by linarith : r≤r+D)] at hx
    change (x-r)^(-1/2:ℝ) = |x-r|^(-1/2:ℝ)
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
  exact hleft'.trans hright'

theorem periodDensity_locallyIntegrable (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    LocallyIntegrable (fun x : ℝ => 2/Real.sqrt (gR E x)) volume := by
  intro r
  have hg : Continuous (gR E) := by unfold gR; fun_prop
  have hm : Measurable (fun x : ℝ => 2/Real.sqrt (gR E x)) :=
    measurable_const.div (Real.continuous_sqrt.measurable.comp hg.measurable)
  by_cases hr : gR E r=0
  · let δ := |cubicQuotient E r r|/2
    have hd : 0<δ := div_pos (abs_pos.mpr (cubicQuotient_ne_zero_at_root E hE hr)) (by norm_num)
    have hqcont : Continuous (cubicQuotient E r) := by unfold cubicQuotient; fun_prop
    have hopen : IsOpen {x | δ < |cubicQuotient E r x|} :=
      isOpen_lt continuous_const hqcont.abs
    have hmem : r ∈ {x | δ < |cubicQuotient E r x|} := by
      change δ < |cubicQuotient E r r|
      dsimp [δ] at *
      linarith
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
    let D := ε/2
    have hD : 0<D := by dsimp [D]; positivity
    refine ⟨Ioo (r-D) (r+D),Ioo_mem_nhds (by linarith) (by linarith),?_⟩
    have hi := (abs_sub_rpow_integrable_interval r D hD).const_mul (2/Real.sqrt δ)
    have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : r-D≤r+D)).mp hi
    apply (hi'.mono_set Ioo_subset_Ioc_self).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=volume) (s:=Ioo (r-D) (r+D))] with x hx
    have hxb : x ∈ Metric.ball r ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      change r-D<x ∧ x<r+D at hx
      dsimp [D] at hx
      constructor <;> linarith
    have hq : δ < |cubicQuotient E r x| := hball hxb
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    by_cases hxg : 0<gR E x
    · have hfact := cubic_factor_at_root E hr x
      have hxne : x≠r := by intro hh; rw [hh,hr] at hxg; exact lt_irrefl _ hxg
      have hxabs : 0 < |x-r| := abs_pos.mpr (sub_ne_zero.mpr hxne)
      have hlow : δ* |x-r| ≤ gR E x := by
        calc δ* |x-r| ≤ |cubicQuotient E r x| * |x-r| :=
                mul_le_mul_of_nonneg_right hq.le hxabs.le
           _ = |gR E x| := by rw [hfact,abs_mul,mul_comm]
           _ = _ := abs_of_pos hxg
      calc
        2/Real.sqrt (gR E x) ≤ 2/Real.sqrt (δ* |x-r|) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (mul_pos hd hxabs))
            (Real.sqrt_le_sqrt hlow)
        _ = (2/Real.sqrt δ)* |x-r|^(-1/2:ℝ) := by
          rw [Real.sqrt_mul hd.le,show (-1/2:ℝ)=-(1/2) by ring,
            Real.rpow_neg hxabs.le,←Real.sqrt_eq_rpow]
          ring
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hxg),div_zero]
      exact mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)
  · let δ := |gR E r|/2
    have hd : 0<δ := div_pos (abs_pos.mpr hr) (by norm_num)
    have hopen : IsOpen {x | δ < |gR E x|} := isOpen_lt continuous_const hg.abs
    have hmem : r ∈ {x | δ < |gR E x|} := by
      change δ < |gR E r|
      dsimp [δ] at *
      linarith
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
    let D := ε/2
    have hD : 0<D := by dsimp [D]; positivity
    refine ⟨Ioo (r-D) (r+D),Ioo_mem_nhds (by linarith) (by linarith),?_⟩
    have hi : IntegrableOn (fun _ : ℝ => 2/Real.sqrt δ) (Ioc (r-D) (r+D)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp intervalIntegrable_const
    apply (hi.mono_set Ioo_subset_Ioc_self).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=volume) (s:=Ioo (r-D) (r+D))] with x hx
    have hxb : x ∈ Metric.ball r ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      change r-D<x ∧ x<r+D at hx
      dsimp [D] at hx
      constructor <;> linarith
    have hq : δ < |gR E x| := hball hxb
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    by_cases hxg : 0<gR E x
    · rw [abs_of_pos hxg] at hq
      exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hd) (Real.sqrt_le_sqrt hq.le)
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hxg),div_zero]
      exact div_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- For every genuine elliptic curve the real period integral exists and
is strictly positive. Only existence of a global minimal model remains
to identify the selected global period. -/
theorem periodModel_integrable_elliptic (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    IntegrableOn (fun x : ℝ => 2/Real.sqrt (gR E x)) {x | 0<gR E x} := by
  apply (periodModel_integrable_iff_compact E).mpr
  exact ((periodDensity_locallyIntegrable E hE).integrableOn_isCompact isCompact_Icc).mono_set inter_subset_right

theorem periodModel_pos_elliptic (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) : 0<periodoModelo E :=
  (periodModel_pos_iff_integrable E).mpr (periodModel_integrable_elliptic E hE)

#print axioms cubicQuotient
#print axioms cubic_factor_at_root
#print axioms cubicQuotient_ne_zero_at_root
#print axioms abs_sub_rpow_integrable_interval
#print axioms periodDensity_locallyIntegrable
#print axioms periodModel_integrable_elliptic
#print axioms periodModel_pos_elliptic
end ATK.BSDRefinedFiniteForced

open Complex Filter Topology MeasureTheory Set
namespace ATK.BSDRefinedFiniteForced
open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base ATK.LigacaoBSD
open WeierstrassCurve
set_option maxHeartbeats 4000000

theorem elliptic_variableChange (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (C : VariableChange ℚ) : (C • E).IsElliptic := by
  apply (isElliptic_iff _).mpr
  rw [variableChange_Δ]
  exact (Units.isUnit _).pow _ |>.mul ((isElliptic_iff E).mp hE)

theorem period_pos_iff_minimal_model (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    0 < periodo E ↔ ∃ C : VariableChange ℚ, MinimalGlobal (C • E) := by
  classical
  unfold periodo
  by_cases h : ∃ C : VariableChange ℚ, MinimalGlobal (C • E)
  · rw [dite_eq_left h]
    exact ⟨fun _ => h,fun _ => periodModel_pos_elliptic _ (elliptic_variableChange E hE h.choose)⟩
  · rw [dite_eq_right h]
    exact ⟨fun hh => False.elim (lt_irrefl _ hh),fun hh => False.elim (h hh)⟩

/-- A real tail, not an artificially discarded small number. Every cutoff
beyond the coefficient bound gives an exact decomposition with an explicit
positive error budget. -/
theorem period_decompose_with_tail (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    {B : ℝ} (hB : periodCutoff E ≤ B) :
    let S := {x : ℝ | 0<gR E x}
    let K := S ∩ Icc (-periodCutoff E) B
    let f := fun x : ℝ => 2/Real.sqrt (gR E x)
    periodoModelo E = (∫ x in K, f x)+(∫ x in Ioi B, f x) := by
  dsimp only
  let S : Set ℝ := {x | 0<gR E x}
  let K := S ∩ Icc (-periodCutoff E) B
  let f : ℝ → ℝ := fun x => 2/Real.sqrt (gR E x)
  change (∫ x in S, f x) = _
  have heq : S=K∪Ioi B := by
    ext x
    constructor
    · intro hx
      by_cases ht : B<x
      · exact Or.inr ht
      · left
        refine ⟨hx,?_,le_of_not_gt ht⟩
        by_contra hn
        have hh := cubic_negative_tail_upper E (le_of_not_ge hn)
        have hxneg : x<0 := by
          have := periodCutoff_ge_one E
          linarith
        have hg : 0 < gR E x := hx
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hxneg.le (sq_nonneg x)]
    · rintro (hx|hx)
      · exact hx.1
      · have hx' := le_trans hB hx.le
        have hpos : 0<x := lt_of_lt_of_le zero_lt_one (le_trans (periodCutoff_ge_one E) hx')
        exact lt_of_lt_of_le (pow_pos hpos 3) (cubic_tail_lower E hx')
  have hdis : Disjoint K (Ioi B) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2.2) hy
  have hiK := (periodModel_integrable_elliptic E hE).mono_set (show K⊆S from inter_subset_left)
  change IntegrableOn f K at hiK
  rw [heq, setIntegral_union hdis measurableSet_Ioi hiK (periodDensity_integrable_tail E hB)]

theorem period_truncation_error_bound (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    {B : ℝ} (hB : periodCutoff E ≤ B) :
    let S := {x : ℝ | 0<gR E x}
    let K := S ∩ Icc (-periodCutoff E) B
    let f := fun x : ℝ => 2/Real.sqrt (gR E x)
    0 ≤ periodoModelo E - (∫ x in K, f x) ∧
      periodoModelo E - (∫ x in K, f x) ≤ 4/Real.sqrt B := by
  dsimp only
  rw [period_decompose_with_tail E hE hB,add_sub_cancel_left]
  exact periodIntegral_tail_bound E hB

#print axioms elliptic_variableChange
#print axioms period_pos_iff_minimal_model
#print axioms period_decompose_with_tail
#print axioms period_truncation_error_bound
end ATK.BSDRefinedFiniteForced

open Filter Topology MeasureTheory Set
namespace ATK.BSDRefinedFiniteForced
open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base ATK.LigacaoBSD
set_option maxHeartbeats 4000000

noncomputable def periodTail (E : WeierstrassCurve ℚ) (B : ℝ) : ℝ :=
  ∫ x in Ioi B, 2/Real.sqrt (gR E x)

theorem periodTail_pos (E : WeierstrassCurve ℚ) {B : ℝ} (hB : periodCutoff E ≤ B) :
    0 < periodTail E B := by
  unfold periodTail
  apply (integral_pos_iff_support_of_nonneg
    (fun x => div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (periodDensity_integrable_tail E hB)).mpr
  have hsub : Ioi B ⊆ Function.support (fun x : ℝ => 2/Real.sqrt (gR E x)) := by
    intro x hx
    have hx0 : 0<x := lt_of_lt_of_le zero_lt_one (le_trans (periodCutoff_ge_one E) (le_trans hB hx.le))
    exact Function.mem_support.mpr (div_pos (by norm_num)
      (Real.sqrt_pos.mpr (lt_of_lt_of_le (pow_pos hx0 3) (cubic_tail_lower E (le_trans hB hx.le))))).ne'
  have hpos : 0 < volume (Ioi B) := isOpen_Ioi.measure_pos volume ⟨B+1,by simp⟩
  have hm : 0 < (volume.restrict (Ioi B)) (Ioi B) := by
    rw [Measure.restrict_apply measurableSet_Ioi,inter_self]
    exact hpos
  exact lt_of_lt_of_le hm (measure_mono hsub)

theorem cubic_normalized_limit (E : WeierstrassCurve ℚ) :
    Tendsto (fun x : ℝ => gR E x / x^3) atTop (𝓝 4) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (((tendsto_const_nhds (x:=(4:ℝ))).add (hi.const_mul (E.b₂ : ℝ))).add
       ((hi.pow 2).const_mul (2*(E.b₄ : ℝ)))).add ((hi.pow 3).const_mul (E.b₆ : ℝ))
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx0 : x≠0 := by linarith
  unfold gR
  field_simp

/-- Uniform two-sided period-tail bound from a concrete enclosure of the
normalized cubic on the entire integration tail. -/
theorem periodTail_squeeze_constants (E : WeierstrassCurve ℚ) {B l u : ℝ}
    (hB : periodCutoff E ≤ B) (hl : 0<l) (hu : 0<u)
    (hg : ∀ x>B, l ≤ gR E x/x^3 ∧ gR E x/x^3 ≤ u) :
    4/Real.sqrt u ≤ Real.sqrt B * periodTail E B ∧
      Real.sqrt B * periodTail E B ≤ 4/Real.sqrt l := by
  have hb : 0<B := lt_of_lt_of_le zero_lt_one (le_trans (periodCutoff_ge_one E) hB)
  have hkernel : ∀ x>B, 0<x := fun x hx => lt_trans hb hx
  have hcomp (c : ℝ) (hc : 0<c) (x : ℝ) (hx : x>B) :
      2/Real.sqrt (c*x^3) = (2/Real.sqrt c)*x^(-3/2:ℝ) := by
    have hx0 := hkernel x hx
    have hroot : Real.sqrt (x^3) = x^(3/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_natCast x 3,←Real.rpow_mul hx0.le]
      norm_num
    rw [Real.sqrt_mul hc.le,hroot,show (-3/2:ℝ)=-(3/2) by ring,Real.rpow_neg hx0.le]
    ring
  have hI (c : ℝ) : IntegrableOn (fun x : ℝ => (2/Real.sqrt c)*x^(-3/2:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (a:=(-3/2:ℝ)) (by norm_num) hb).const_mul _
  have hint (c : ℝ) : (∫ x in Ioi B, (2/Real.sqrt c)*x^(-3/2:ℝ)) =
      (4/Real.sqrt c)/Real.sqrt B := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ)< -1) hb]
    rw [show (-3/2:ℝ)+1=-(1/2) by ring,Real.rpow_neg hb.le,←Real.sqrt_eq_rpow]
    ring
  have hL : (4/Real.sqrt u)/Real.sqrt B ≤ periodTail E B := by
    rw [←hint]
    unfold periodTail
    apply setIntegral_mono_on (hI u) (periodDensity_integrable_tail E hB) measurableSet_Ioi
    intro x hx
    have hx0 := hkernel x hx
    have hh := (div_le_iff₀ (pow_pos hx0 3)).mp (hg x hx).2
    rw [←hcomp u hu x hx]
    exact div_le_div_of_nonneg_left (by norm_num)
      (Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hl (pow_pos hx0 3))
         ((le_div_iff₀ (pow_pos hx0 3)).mp (hg x hx).1)))
      (Real.sqrt_le_sqrt hh)
  have hU : periodTail E B ≤ (4/Real.sqrt l)/Real.sqrt B := by
    rw [←hint]
    unfold periodTail
    apply setIntegral_mono_on (periodDensity_integrable_tail E hB) (hI l) measurableSet_Ioi
    intro x hx
    have hx0 := hkernel x hx
    have hh := (le_div_iff₀ (pow_pos hx0 3)).mp (hg x hx).1
    rw [←hcomp l hl x hx]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (mul_pos hl (pow_pos hx0 3))) (Real.sqrt_le_sqrt hh)
  have hs : 0<Real.sqrt B := Real.sqrt_pos.mpr hb
  exact ⟨by simpa only [mul_comm] using (div_le_iff₀ hs).mp hL,
    by simpa only [mul_comm] using (le_div_iff₀ hs).mp hU⟩

theorem periodTail_normalized_limit (E : WeierstrassCurve ℚ) :
    Tendsto (fun B => Real.sqrt B * periodTail E B) atTop (𝓝 2) := by
  have hcont : ContinuousAt (fun c : ℝ => 4/Real.sqrt c) 4 :=
    continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hval : (4:ℝ)/Real.sqrt 4 = 2 := by norm_num
  have hc : Tendsto (fun c : ℝ => 4/Real.sqrt c) (𝓝 4) (𝓝 2) := by
    change Tendsto (fun c : ℝ => 4/Real.sqrt c) (𝓝 4) (𝓝 (4/Real.sqrt 4)) at hcont
    simpa only [hval] using hcont
  rw [tendsto_order]
  constructor
  · intro a ha
    have hA : ∀ᶠ c : ℝ in 𝓝 4, a < 4/Real.sqrt c :=
      hc.eventually (eventually_gt_nhds ha)
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hA
    let δ := ε/2
    have hd : 0<δ := by dsimp [δ]; positivity
    have hplus : a < 4/Real.sqrt (4+δ) := he (by
      rw [Metric.mem_ball,Real.dist_eq,show (4+δ)-4=δ by ring,abs_of_pos hd]
      dsimp [δ]; linarith)
    have hh := (cubic_normalized_limit E).eventually (eventually_lt_nhds (show (4:ℝ)<4+δ by linarith))
    obtain ⟨C,hC⟩ := eventually_atTop.mp hh
    have hminus := (cubic_normalized_limit E).eventually (eventually_gt_nhds (show (1:ℝ)<4 by norm_num))
    obtain ⟨D,hD⟩ := eventually_atTop.mp hminus
    filter_upwards [eventually_ge_atTop C,eventually_ge_atTop D,eventually_ge_atTop (periodCutoff E)] with B hBC hBD hB
    have h := periodTail_squeeze_constants E hB (l:=1) (u:=4+δ) (by norm_num) (by linarith)
      (fun x hx => ⟨(hD x (le_trans hBD hx.le)).le,(hC x (le_trans hBC hx.le)).le⟩)
    exact lt_of_lt_of_le hplus h.1
  · intro b hb
    have hA : ∀ᶠ c : ℝ in 𝓝 4, 4/Real.sqrt c < b :=
      hc.eventually (eventually_lt_nhds hb)
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hA
    let δ := min 1 (ε/2)
    have hd : 0<δ := lt_min (by norm_num) (by positivity)
    have hdle : δ≤1 := min_le_left _ _
    have hdε : δ<ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hminus : 4/Real.sqrt (4-δ) < b := he (by
      rw [Metric.mem_ball,Real.dist_eq,show (4-δ)-4= -δ by ring,abs_neg,abs_of_pos hd]
      exact hdε)
    have hh := (cubic_normalized_limit E).eventually (eventually_gt_nhds (show (4-δ:ℝ)<4 by linarith))
    obtain ⟨C,hC⟩ := eventually_atTop.mp hh
    have hplus := (cubic_normalized_limit E).eventually (eventually_lt_nhds (show (4:ℝ)<5 by norm_num))
    obtain ⟨D,hD⟩ := eventually_atTop.mp hplus
    filter_upwards [eventually_ge_atTop C,eventually_ge_atTop D,eventually_ge_atTop (periodCutoff E)] with B hBC hBD hB
    have h := periodTail_squeeze_constants E hB (l:=4-δ) (u:=5) (by linarith) (by norm_num)
      (fun x hx => ⟨(hC x (le_trans hBC hx.le)).le,(hD x (le_trans hBD hx.le)).le⟩)
    exact lt_of_le_of_lt h.2 hminus

/-- The positive tail decays to the exact real zero, but no finite positive
cutoff is replaced with an exact zero. -/
theorem periodTail_tendsto_zero (E : WeierstrassCurve ℚ) :
    Tendsto (periodTail E) atTop (𝓝 0) := by
  have h := (Real.tendsto_sqrt_atTop.inv_tendsto_atTop).const_mul (4:ℝ)
  have hg : Tendsto (fun B : ℝ => 4/Real.sqrt B) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero] using h
  apply squeeze_zero' _ _ hg
  · filter_upwards [eventually_ge_atTop (periodCutoff E)] with B hB
    exact (periodTail_pos E hB).le
  · filter_upwards [eventually_ge_atTop (periodCutoff E)] with B hB
    exact (periodIntegral_tail_bound E hB).2

theorem periodTruncationError_normalized_limit (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    Tendsto (fun B => Real.sqrt B *
      (periodoModelo E - ∫ x in ({x : ℝ | 0<gR E x} ∩ Icc (-periodCutoff E) B),
        2/Real.sqrt (gR E x))) atTop (𝓝 2) := by
  apply (periodTail_normalized_limit E).congr'
  filter_upwards [eventually_ge_atTop (periodCutoff E)] with B hB
  rw [period_decompose_with_tail E hE hB,add_sub_cancel_left]
  rfl

#print axioms periodTail_tendsto_zero
#print axioms periodTruncationError_normalized_limit
#print axioms periodTail
#print axioms periodTail_pos
#print axioms cubic_normalized_limit
#print axioms periodTail_squeeze_constants
#print axioms periodTail_normalized_limit
end ATK.BSDRefinedFiniteForced

namespace ATK.BSDRefinedFiniteForced
open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base ATK.LURNI

/-- Genuine analytic cross-product is nonzero. No extra scale-domain
hypothesis is needed for its normalized comparison with the arithmetic side. -/
theorem real_crossProduct_nonzero {E : WeierstrassCurve ℚ} (hE : E.IsElliptic) (Lc : LFunctionContinued E) :
    (coefLider Lc).re * (ordemTorsao E : ℝ)^2 ≠ 0 := by
  let _ := hE
  exact mul_ne_zero (coefficient_real_nonzero Lc)
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (ordemTorsao_pos E))))

theorem crossProduct_iff_balance_one {E : WeierstrassCurve ℚ} (hE : E.IsElliptic) (Lc : LFunctionContinued E) :
    (coefLider Lc).re * (ordemTorsao E : ℝ)^2 = realArithmeticProduct E ↔
    realBalance ((coefLider Lc).re * (ordemTorsao E : ℝ)^2)
      (realArithmeticProduct E) = 1 :=
  (real_balance_eq_one_iff (Or.inl (real_crossProduct_nonzero hE Lc))).symm

def ExactOrientedCoefficientGlobal : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ Lc : LFunctionContinued E,
    realBalance ((coefLider Lc).re * (ordemTorsao E : ℝ)^2)
      (realArithmeticProduct E) = 1

theorem oriented_coefficient_iff_real_crossProduct :
    ExactOrientedCoefficientGlobal ↔ ExactRealCrossProductGlobal := by
  constructor
  · intro h E hE
    obtain ⟨Lc,hLc⟩ := h E hE
    exact ⟨Lc,(crossProduct_iff_balance_one hE Lc).mpr hLc⟩
  · intro h E hE
    obtain ⟨Lc,hLc⟩ := h E hE
    exact ⟨Lc,(crossProduct_iff_balance_one hE Lc).mp hLc⟩

theorem refinedOpen_iff_oriented_coefficient :
    ATK.Conditional.BSD.RefinedOpen modeloCompleto ↔ ExactOrientedCoefficientGlobal :=
  refinedOpen_iff_real_crossProduct_global.trans oriented_coefficient_iff_real_crossProduct.symm

#print axioms real_crossProduct_nonzero
#print axioms crossProduct_iff_balance_one
#print axioms oriented_coefficient_iff_real_crossProduct
#print axioms refinedOpen_iff_oriented_coefficient
end ATK.BSDRefinedFiniteForced
