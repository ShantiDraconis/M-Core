import ATK.BaseRiemannXi
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Analytic.Order

open Complex ComplexConjugate Filter Topology Set
namespace ATK.ReflectedZeroField

/-- A conjugate-reflected pair at horizontal offsets +a and -a, and height difference b. -/
noncomputable def pairField (x a b : ℝ) : ℝ :=
  (x-a)/((x-a)^2+b^2) + (x+a)/((x+a)^2+b^2)

noncomputable def pairDenom (x a b : ℝ) : ℝ :=
  ((x-a)^2+b^2)*((x+a)^2+b^2)

theorem pair_field_exact (x a b : ℝ)
    (h₁ : (x-a)^2+b^2 ≠ 0) (h₂ : (x+a)^2+b^2 ≠ 0) :
    pairField x a b = 2*x*(x^2+b^2-a^2)/pairDenom x a b := by
  unfold pairField pairDenom
  field_simp
  ring

theorem pair_denom_pos (x a b : ℝ)
    (h₁ : (x-a)^2+b^2 ≠ 0) (h₂ : (x+a)^2+b^2 ≠ 0) :
    0 < pairDenom x a b := by
  unfold pairDenom
  exact mul_pos (lt_of_le_of_ne (by positivity) h₁.symm) (lt_of_le_of_ne (by positivity) h₂.symm)

/-- A reflected zero pair contributes positively precisely outside its horizontal-offset circle. -/
theorem pair_positive_iff (x a b : ℝ) (hx : 0 < x)
    (h₁ : (x-a)^2+b^2 ≠ 0) (h₂ : (x+a)^2+b^2 ≠ 0) :
    0 < pairField x a b ↔ a^2 < x^2+b^2 := by
  rw [pair_field_exact x a b h₁ h₂]
  have hd := pair_denom_pos x a b h₁ h₂
  constructor
  · intro h
    have h' := (lt_div_iff₀ hd).mp h
    simp at h'
    have hh := (mul_pos_iff_of_pos_left (show 0 < 2*x by positivity)).mp h'
    linarith
  · intro h
    exact div_pos (mul_pos (by positivity) (by linarith)) hd

/-- Inside the circle, the pair has strictly negative horizontal contribution. -/
theorem pair_negative_iff (x a b : ℝ) (hx : 0 < x)
    (h₁ : (x-a)^2+b^2 ≠ 0) (h₂ : (x+a)^2+b^2 ≠ 0) :
    pairField x a b < 0 ↔ x^2+b^2 < a^2 := by
  rw [pair_field_exact x a b h₁ h₂]
  have hd := pair_denom_pos x a b h₁ h₂
  constructor
  · intro h
    have h' := (div_lt_iff₀ hd).mp h
    simp at h'
    by_contra! hn
    have hh := mul_nonneg (show 0 ≤ 2*x by positivity) (show 0 ≤ x^2+b^2-a^2 by linarith)
    linarith
  · intro h
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) hd

theorem pair_zero_iff (x a b : ℝ) (hx : 0 < x)
    (h₁ : (x-a)^2+b^2 ≠ 0) (h₂ : (x+a)^2+b^2 ≠ 0) :
    pairField x a b = 0 ↔ x^2+b^2 = a^2 := by
  rw [pair_field_exact x a b h₁ h₂, div_eq_zero_iff, or_iff_left (pair_denom_pos x a b h₁ h₂).ne',
    mul_eq_zero, or_iff_right (by positivity : 2*x ≠ 0)]
  exact sub_eq_zero

/-- Exact local field of one reflected pair, expressed through inverse complex displacements. -/
theorem reflected_term (s ρ : ℂ) :
    (1/(s-ρ)).re - (1/(1-conj s-ρ)).re =
      pairField (s.re-1/2) (ρ.re-1/2) (s.im-ρ.im) := by
  rw [one_div, one_div, Complex.inv_re, Complex.inv_re]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im]
  unfold pairField
  have h₁ : s.re-1/2-(ρ.re-1/2) = s.re-ρ.re := by ring
  have h₂ : s.re-1/2+(ρ.re-1/2) = -(1-s.re-ρ.re) := by ring
  rw [h₁, h₂]
  have h₃ : 0 - -s.im - ρ.im = s.im-ρ.im := by ring
  rw [h₃]
  simp only [neg_sq, neg_div]
  have hsq₁ : (s.re-ρ.re)*(s.re-ρ.re) = (s.re-ρ.re)^2 := by ring
  have hsq₂ : (1-s.re-ρ.re)*(1-s.re-ρ.re) = (1-s.re-ρ.re)^2 := by ring
  have hsq₃ : (s.im-ρ.im)*(s.im-ρ.im) = (s.im-ρ.im)^2 := by ring
  rw [hsq₁, hsq₂, hsq₃]
  ring


open ATK.BaseRiemannXi

noncomputable def xiHorizontal (s : ℂ) : ℝ := (logDeriv riemannXi s).re

-- The following reflection proofs reproduce the historical Lagarias argument.
/-- `ξ′(1 − s) = −ξ′(s)`. -/
theorem deriv_reflexao (s : ℂ) : deriv riemannXi (1 - s) = -deriv riemannXi s := by
  have h : (fun x => riemannXi (1 - x)) = riemannXi := funext riemannXi_one_sub
  have e := deriv_comp_const_sub (f := riemannXi) (a := 1) (x := s)
  rw [h] at e
  rw [e, neg_neg]

/-- `ξ′(s̄) = conj ξ′(s)`. -/
theorem deriv_conj (s : ℂ) : deriv riemannXi (conj s) = conj (deriv riemannXi s) := by
  have h : (conj ∘ riemannXi ∘ conj) = riemannXi := by
    funext w
    simp [Function.comp, riemannXi_conj]
  have e := congrFun (deriv_conj_conj (f := riemannXi)) (conj s)
  rw [h] at e
  simpa using e

theorem logDeriv_reflexao (s : ℂ) : logDeriv riemannXi (1 - s) = -logDeriv riemannXi s := by
  simp only [logDeriv_apply, deriv_reflexao, riemannXi_one_sub, neg_div]

theorem logDeriv_conj (s : ℂ) : logDeriv riemannXi (conj s) = conj (logDeriv riemannXi s) := by
  simp only [logDeriv_apply, deriv_conj, riemannXi_conj, map_div₀]

/-- **`L(1 − s̄) = −L(s)`.** -/
theorem xiHorizontal_antissim (s : ℂ) : xiHorizontal (1 - conj s) = -xiHorizontal s := by
  unfold xiHorizontal
  rw [logDeriv_reflexao, logDeriv_conj, neg_re, conj_re]


/-- Global reflection removes the constant and the convergence-correction terms.
    The two original canonical sums must be genuinely established. -/
theorem xi_pair_sum_of_representation {ι : Type*} (r : ι → ℂ) (B : ℝ) (s : ℂ)
    (hS : Summable (fun q => (1/(s-r q)+1/r q).re))
    (hW : Summable (fun q => (1/(1-conj s-r q)+1/r q).re))
    (h₁ : xiHorizontal s = B + ∑' q, (1/(s-r q)+1/r q).re)
    (h₂ : xiHorizontal (1-conj s) = B + ∑' q, (1/(1-conj s-r q)+1/r q).re) :
    Summable (fun q => pairField (s.re-1/2) ((r q).re-1/2) (s.im-(r q).im)) ∧
      2*xiHorizontal s = ∑' q, pairField (s.re-1/2) ((r q).re-1/2) (s.im-(r q).im) := by
  have hp : (fun q => (1/(s-r q)+1/r q).re - (1/(1-conj s-r q)+1/r q).re) =
      (fun q : ι => pairField (s.re-1/2) ((r q).re-1/2) (s.im-(r q).im)) := by
    funext q
    rw [← reflected_term s (r q), Complex.add_re, Complex.add_re]
    ring
  have hsum := hS.sub hW
  rw [hp] at hsum
  refine ⟨hsum, ?_⟩
  rw [← hp, hS.tsum_sub hW]
  rw [xiHorizontal_antissim] at h₂
  linarith

end ATK.ReflectedZeroField
#print axioms ATK.ReflectedZeroField.pair_field_exact
#print axioms ATK.ReflectedZeroField.pair_denom_pos
#print axioms ATK.ReflectedZeroField.pair_positive_iff
#print axioms ATK.ReflectedZeroField.pair_negative_iff
#print axioms ATK.ReflectedZeroField.pair_zero_iff
#print axioms ATK.ReflectedZeroField.reflected_term

#print axioms ATK.ReflectedZeroField.deriv_reflexao
#print axioms ATK.ReflectedZeroField.deriv_conj
#print axioms ATK.ReflectedZeroField.logDeriv_reflexao
#print axioms ATK.ReflectedZeroField.logDeriv_conj
#print axioms ATK.ReflectedZeroField.xiHorizontal_antissim
#print axioms ATK.ReflectedZeroField.xi_pair_sum_of_representation
