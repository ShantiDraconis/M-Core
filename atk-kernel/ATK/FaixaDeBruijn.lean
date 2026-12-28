import Mathlib

/-!
# ATK — Lema da faixa de de Bruijn para polinômios reais

Se `P ∈ ℂ[X]` é real (`P(z̄) = conj P(z)`) e todas as raízes têm `|Im r| ≤ Δ`, então todo zero `w` de
`P(z + ia) + P(z − ia)` (`a > 0`) é real ou satisfaz `(Im w)² + a² ≤ Δ²`.

É o passo `cos(aD)` da prova de de Bruijn (1950) de que o fluxo do calor encolhe a faixa dos zeros:
`(Im)²` cai `a²` a cada passo. Prova raiz a raiz: com `X = (x − x_r)²`,
`|z₁ − r|²|z₁ − r̄|² − |z₂ − r|²|z₂ − r̄|² = 8ya(X + y² + a² − y_r²)` para `z₁,₂ = x + i(y ± a)`.
-/

open Polynomial Complex

namespace ATK.FaixaDeBruijn

/-- Desigualdade raiz a raiz. -/
theorem par (x xr yr y a : ℝ) (hy : 0 < y) (ha : 0 < a) (h : yr ^ 2 < y ^ 2 + a ^ 2) :
    ((x - xr) ^ 2 + (y - a - yr) ^ 2) * ((x - xr) ^ 2 + (-(y - a) - yr) ^ 2) <
      ((x - xr) ^ 2 + (y + a - yr) ^ 2) * ((x - xr) ^ 2 + (-(y + a) - yr) ^ 2) := by
  have key : ((x - xr) ^ 2 + (y + a - yr) ^ 2) * ((x - xr) ^ 2 + (-(y + a) - yr) ^ 2) -
      ((x - xr) ^ 2 + (y - a - yr) ^ 2) * ((x - xr) ^ 2 + (-(y - a) - yr) ^ 2) =
      8 * y * a * ((x - xr) ^ 2 + (y ^ 2 + a ^ 2 - yr ^ 2)) := by ring
  have : 0 < 8 * y * a * ((x - xr) ^ 2 + (y ^ 2 + a ^ 2 - yr ^ 2)) := by
    have : 0 < (x - xr) ^ 2 + (y ^ 2 + a ^ 2 - yr ^ 2) := by nlinarith [sq_nonneg (x - xr)]
    positivity
  linarith

theorem prod_le {s : Multiset ℂ} {f g : ℂ → ℝ} (h : ∀ r ∈ s, 0 ≤ f r ∧ f r ≤ g r) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hr := h r (Multiset.mem_cons_self r s)
    have hs : ∀ q ∈ s, 0 ≤ f q ∧ f q ≤ g q := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have h0 : 0 ≤ (s.map f).prod := Multiset.prod_nonneg (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx; exact (hs q hq).1)
    exact mul_le_mul hr.2 (ih hs) h0 (hr.1.trans hr.2)

theorem prod_lt {s : Multiset ℂ} (hs0 : s ≠ 0) {f g : ℂ → ℝ} (h : ∀ r ∈ s, 0 ≤ f r ∧ f r < g r) :
    (s.map f).prod < (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs0
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hr := h r (Multiset.mem_cons_self r s)
    have hs : ∀ q ∈ s, 0 ≤ f q ∧ f q < g q := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have hle : (s.map f).prod ≤ (s.map g).prod := prod_le (fun q hq => ⟨(hs q hq).1, (hs q hq).2.le⟩)
    have hpos : 0 < (s.map g).prod := Multiset.prod_pos (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx; exact lt_of_le_of_lt (hs q hq).1 (hs q hq).2)
    calc f r * (s.map f).prod ≤ f r * (s.map g).prod := mul_le_mul_of_nonneg_left hle hr.1
      _ < g r * (s.map g).prod := mul_lt_mul_of_pos_right hr.2 hpos

/-- `normSq (P z) · normSq (P z̄)` como produto sobre as raízes. -/
theorem fator (P : ℂ[X]) (z : ℂ) :
    normSq (P.eval z) * normSq (P.eval (starRingEnd ℂ z)) =
      (normSq P.leadingCoeff) ^ 2 *
        (P.roots.map fun r => normSq (z - r) * normSq (starRingEnd ℂ z - r)).prod := by
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  have ev : ∀ v : ℂ, P.eval v = P.leadingCoeff * (P.roots.map fun r => v - r).prod := by
    intro v
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 1
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  rw [ev z, ev (starRingEnd ℂ z), map_mul, map_mul, map_multiset_prod, map_multiset_prod,
    Multiset.map_map, Multiset.map_map, Multiset.prod_map_mul]
  simp only [Function.comp_def]
  ring

theorem aux {P : ℂ[X]} (hP : P ≠ 0) (hreal : ∀ z, P.eval (starRingEnd ℂ z) = starRingEnd ℂ (P.eval z))
    {Δ a : ℝ} (ha : 0 < a) (hr : ∀ r ∈ P.roots, r.im ^ 2 ≤ Δ ^ 2) {w : ℂ}
    (hw : P.eval (w + a * I) + P.eval (w - a * I) = 0) (hy : 0 < w.im) : w.im ^ 2 + a ^ 2 ≤ Δ ^ 2 := by
  by_contra hc
  rw [not_le] at hc
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  -- normas iguais
  have heq : P.eval (w + a * I) = -P.eval (w - a * I) := eq_neg_of_add_eq_zero_left hw
  have hN : ∀ z, normSq (P.eval z) * normSq (P.eval (starRingEnd ℂ z)) = normSq (P.eval z) ^ 2 := by
    intro z; rw [hreal, Complex.normSq_conj]; ring
  have e1 : normSq (P.eval (w + a * I)) = normSq (P.eval (w - a * I)) := by rw [heq, Complex.normSq_neg]
  by_cases h0 : P.roots = 0
  · -- `P` constante
    have hd : P.natDegree = 0 := by
      rw [← IsAlgClosed.card_roots_eq_natDegree (p := P), h0]; rfl
    rw [eq_C_of_natDegree_eq_zero hd] at hw
    simp only [eval_C] at hw
    have : P.coeff 0 = 0 := by linear_combination hw / 2
    rw [eq_C_of_natDegree_eq_zero hd, this, C_0] at hP
    exact hP rfl
  · have hlt : (P.roots.map fun r => normSq ((w - a * I) - r) * normSq (starRingEnd ℂ (w - a * I) - r)).prod <
        (P.roots.map fun r => normSq ((w + a * I) - r) * normSq (starRingEnd ℂ (w + a * I) - r)).prod := by
      apply prod_lt h0
      intro r hrr
      refine ⟨mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), ?_⟩
      simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re,
        ofReal_im, I_re, I_im, conj_re, conj_im]
      have := par w.re r.re r.im w.im a hy ha (by nlinarith [hr r hrr])
      nlinarith [this]
    have f1 := fator P (w + a * I)
    have f2 := fator P (w - a * I)
    rw [hN] at f1 f2
    have hpos : 0 < (normSq P.leadingCoeff) ^ 2 := by
      have := Complex.normSq_pos.mpr hlc; positivity
    have : normSq (P.eval (w - a * I)) ^ 2 < normSq (P.eval (w + a * I)) ^ 2 := by
      rw [f1, f2]; exact mul_lt_mul_of_pos_left hlt hpos
    rw [e1] at this
    exact lt_irrefl _ this

/-- **Lema da faixa (de Bruijn)**: zeros de `P(z + ia) + P(z − ia)` são reais ou têm `(Im w)² + a² ≤ Δ²`. -/
theorem faixa_media {P : ℂ[X]} (hP : P ≠ 0)
    (hreal : ∀ z, P.eval (starRingEnd ℂ z) = starRingEnd ℂ (P.eval z))
    {Δ a : ℝ} (ha : 0 < a) (hr : ∀ r ∈ P.roots, r.im ^ 2 ≤ Δ ^ 2) {w : ℂ}
    (hw : P.eval (w + a * I) + P.eval (w - a * I) = 0) : w.im = 0 ∨ w.im ^ 2 + a ^ 2 ≤ Δ ^ 2 := by
  rcases lt_trichotomy w.im 0 with h | h | h
  · right
    have hw' : P.eval (starRingEnd ℂ w + a * I) + P.eval (starRingEnd ℂ w - a * I) = 0 := by
      have e1 : starRingEnd ℂ w + a * I = starRingEnd ℂ (w - a * I) := by
        simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have e2 : starRingEnd ℂ w - a * I = starRingEnd ℂ (w + a * I) := by
        simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [e1, e2, hreal, hreal, ← map_add, add_comm, hw, map_zero]
    have := aux hP hreal ha hr hw' (by simp [Complex.conj_im]; linarith)
    simpa [Complex.conj_im] using this
  · left; exact h
  · right; exact aux hP hreal ha hr hw h

end ATK.FaixaDeBruijn

#print axioms ATK.FaixaDeBruijn.faixa_media
