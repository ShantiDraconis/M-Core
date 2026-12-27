import ATK.ReflectedZeroFieldAdaptive41
open Complex ComplexConjugate Filter Topology Set
namespace ATK.ReflectedZeroFieldTail42
open ATK.BaseRiemannXi ATK.ReflectedZeroField ATK.ReflectedZeroFieldXi
open ATK.ReflectedZeroFieldLocal ATK.ReflectedZeroFieldAdaptive41
open ATK.ZeroClasses.Canonico ATK.ZeroClasses.CanonicoInteira ATK.ZeroClasses.LagariasHadamard

/-- Absolute far-field bound with explicit coefficient, from the two fractions. -/
theorem pair_far_bound (x a b : ℝ) (hx : 0 ≤ x) (ha : |a| ≤ 1/2)
    (hb : 1 ≤ b^2) :
    |pairField x a b| ≤ 2*(2*x+1)*(1/(1+b^2)) := by
  have h1 : 0 < (x-a)^2+b^2 := by linarith [sq_nonneg (x-a)]
  have h2 : 0 < (x+a)^2+b^2 := by linarith [sq_nonneg (x+a)]
  have hbpos : 0 < b^2 := by linarith
  have hnum1 : |x-a| ≤ x+1/2 := by
    calc
      |x-a| = |x + -a| := by rw [sub_eq_add_neg]
      _ ≤ |x|+|-a| := abs_add_le _ _
      _ ≤ x+1/2 := by rw [abs_neg, abs_of_nonneg hx]; linarith
  have hnum2 : |x+a| ≤ x+1/2 := by
    calc
      |x+a| ≤ |x|+|a| := abs_add_le _ _
      _ ≤ x+1/2 := by rw [abs_of_nonneg hx]; linarith
  have hf1 : |(x-a)/((x-a)^2+b^2)| ≤ (x+1/2)/(b^2) := by
    rw [abs_div, abs_of_pos h1]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hbpos (by linarith [sq_nonneg (x-a)])).trans
      (div_le_div_of_nonneg_right hnum1 hbpos.le)
  have hf2 : |(x+a)/((x+a)^2+b^2)| ≤ (x+1/2)/(b^2) := by
    rw [abs_div, abs_of_pos h2]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hbpos (by linarith [sq_nonneg (x+a)])).trans
      (div_le_div_of_nonneg_right hnum2 hbpos.le)
  calc
    |pairField x a b| ≤ |(x-a)/((x-a)^2+b^2)| + |(x+a)/((x+a)^2+b^2)| := abs_add_le _ _
    _ ≤ (2*x+1)/(b^2) := by linarith [hf1,hf2, show (x+1/2)/(b^2)+(x+1/2)/(b^2) = (2*x+1)/(b^2) by ring]
    _ ≤ 2*(2*x+1)*(1/(1+b^2)) := by
      rw [mul_one_div, div_le_div_iff₀ hbpos (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ 2*x+1 by linarith) (show 0 ≤ b^2-1 by linarith)]

theorem field_far_bound {s : ℂ} (hs : 1/2 < s.re) (q : ZM)
    (hq : 1 ≤ |(rZ q).im-s.im|) :
    |fieldTerm s q| ≤ 4*s.re*wz s.im q := by
  obtain ⟨_,h0,h1⟩ := q.1.2
  have ha : |(rZ q).re-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hb : 1 ≤ (s.im-(rZ q).im)^2 := by
    nlinarith [sq_abs ((rZ q).im-s.im)]
  have h := pair_far_bound (s.re-1/2) ((rZ q).re-1/2) (s.im-(rZ q).im) (by linarith) ha hb
  unfold fieldTerm wz
  convert h using 1 <;> ring

/-- A computable partial budget is a certified lower bound for the actual global positive budget. -/
theorem positive_partial_le {s : ℂ} (hξ : riemannXi s ≠ 0) (J : Finset ZM) :
    (∑ q ∈ J, (|fieldTerm s q|+fieldTerm s q)/2) ≤ positiveBudget s := by
  have hf : Summable (fieldTerm s) := (xi_pair_sum hξ).1
  have hP := (hf.abs.add hf).div_const 2
  exact hP.sum_le_tsum J (fun q _ => by
    have := neg_abs_le (fieldTerm s q)
    linarith)

/-- Positive-budget dominance admits a finite (pointwise) certificate. -/
theorem dominance_iff_finite_certificate {s : ℂ} (hs : 1/2 < s.re)
    (hξ : riemannXi s ≠ 0) :
    negativeBudget s < positiveBudget s ↔
       ∃ J : Finset ZM, (∑ q ∈ adaptiveWindow s, -fieldTerm s q) <
          ∑ q ∈ J, (|fieldTerm s q|+fieldTerm s q)/2 := by
  rw [← adaptive_budget_exact hs hξ]
  constructor
  · intro h
    have hf : Summable (fieldTerm s) := (xi_pair_sum hξ).1
    have hP := (hf.abs.add hf).div_const 2
    have hev := hP.hasSum.eventually (lt_mem_nhds h)
    exact hev.exists
  · rintro ⟨J,hJ⟩
    exact hJ.trans_le (positive_partial_le hξ J)

/-- Finite-certificate variant of the global RH criterion. No uniform family
    of such certificates has been constructed. -/
theorem finite_certificate_iff_RH :
    (∀ s : ℂ, 1/2 < s.re → riemannXi s ≠ 0 →
      ∃ J : Finset ZM, (∑ q ∈ adaptiveWindow s, -fieldTerm s q) <
        ∑ q ∈ J, (|fieldTerm s q|+fieldTerm s q)/2) ↔ RiemannHypothesis := by
  rw [← budget_dominance_iff_RH]
  constructor
  · intro h s hs hξ
    exact (dominance_iff_finite_certificate hs hξ).mpr (h s hs hξ)
  · intro h s hs hξ
    exact (dominance_iff_finite_certificate hs hξ).mp (h s hs hξ)

/-- Every contribution outside the finite height window is nonnegative. -/
theorem field_nonneg_far {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0)
    (q : ZM) (hq : q ∉ perto s.im) : 0 ≤ fieldTerm s q := by
  by_contra! hneg
  exact hq (mem_perto.mpr ((negative_term_local hs hξ q hneg).le.trans (by norm_num)))

/-- Effective enclosure for the genuine horizontal field, whenever the finite
    set contains the near-height window. The analytic weight tail is explicit. -/
theorem field_finite_enclosure {s : ℂ} (hs : 1/2 < s.re) (hξ : riemannXi s ≠ 0)
    (J : Finset ZM) (hJ : perto s.im ⊆ J) :
    (∑ q ∈ J, fieldTerm s q) ≤ 2*xiHorizontal s ∧
    2*xiHorizontal s ≤ (∑ q ∈ J, fieldTerm s q) +
      4*s.re*(∑' q : {q : ZM // q ∉ J}, wz s.im q) := by
  have hf : Summable (fieldTerm s) := (xi_pair_sum hξ).1
  have hdec := hf.sum_add_tsum_subtype_compl J
  have heq : 2*xiHorizontal s = ∑' q : ZM, fieldTerm s q := (xi_pair_sum hξ).2
  rw [← heq] at hdec
  have hnon (q : {q : ZM // q ∉ J}) : 0 ≤ fieldTerm s q :=
    field_nonneg_far hs hξ q (fun h => q.2 (hJ h))
  have hbound (q : {q : ZM // q ∉ J}) : fieldTerm s q ≤ 4*s.re*wz s.im q := by
    have hfar : 1 ≤ |(rZ q).im-s.im| := by
      by_contra! hh
      exact q.2 (hJ (mem_perto.mpr hh.le))
    exact (le_abs_self _).trans (field_far_bound hs q hfar)
  have htailNon : 0 ≤ ∑' q : {q : ZM // q ∉ J}, fieldTerm s q := tsum_nonneg hnon
  have hfsub := hf.subtype (fun q => q ∉ J)
  have hwsub := (summable_wz s.im).subtype (fun q => q ∉ J)
  have ht := hfsub.tsum_le_tsum hbound (hwsub.mul_left (4*s.re))
  change (∑' q : {q : ZM // q ∉ J}, fieldTerm s q) ≤
    ∑' q : {q : ZM // q ∉ J}, 4*s.re*wz s.im q at ht
  rw [tsum_mul_left] at ht
  constructor <;> linarith

/-- A single finite positive signed sum containing the near window certifies
    strictly positive horizontal field at the specified nonzero xi point. -/
theorem positive_of_finite_signed_sum {s : ℂ} (hs : 1/2 < s.re)
    (hξ : riemannXi s ≠ 0) (J : Finset ZM) (hJ : perto s.im ⊆ J)
    (hp : 0 < ∑ q ∈ J, fieldTerm s q) : 0 < xiHorizontal s := by
  have h := (field_finite_enclosure hs hξ J hJ).1
  linarith

end ATK.ReflectedZeroFieldTail42
#print axioms ATK.ReflectedZeroFieldTail42.pair_far_bound
#print axioms ATK.ReflectedZeroFieldTail42.field_far_bound
#print axioms ATK.ReflectedZeroFieldTail42.positive_partial_le
#print axioms ATK.ReflectedZeroFieldTail42.dominance_iff_finite_certificate
#print axioms ATK.ReflectedZeroFieldTail42.finite_certificate_iff_RH

#print axioms ATK.ReflectedZeroFieldTail42.field_nonneg_far
#print axioms ATK.ReflectedZeroFieldTail42.field_finite_enclosure
#print axioms ATK.ReflectedZeroFieldTail42.positive_of_finite_signed_sum
