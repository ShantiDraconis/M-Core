import ATK.N6Montagem
import ATK.N6TerminalReplay
open Complex Filter Topology Metric Set MeasureTheory Polynomial
namespace ATK.N6Montagem
open ATK.DBN ATK.DBNF ATK.CalorCosh ATK.CalorFaixa ATK.Hurwitz
theorem faixa_H_de_aproximantes_general {B : ℝ} (hB0 : 0 ≤ B) (p : ℕ → ℝ[X]) (c : ℂ) (hc : c ≠ 0) (hp0 : ∀ N, p N ≠ 0)
    (hroots : ∀ N, ∀ r ∈ ((p N).map (algebraMap ℝ ℂ)).roots, r.im ^ 2 ≤ B)
    (hconv : ∀ z0 r, TendstoUniformlyOn (fun N z => ((p N).map (algebraMap ℝ ℂ)).eval z)
      (fun z => c * H 0 z) atTop (closedBall z0 r))
    {t : ℝ} (ht : 0 < t) : ∀ z, H t z = 0 → z.im ^ 2 ≤ max (B - 2 * t) 0 := by
  -- passo A: faixa de `G n a` para `n ≥ 1`
  have hA : ∀ n : ℕ, ∀ z, G (n + 1) (Real.sqrt (2 * t / ((n + 1 : ℕ) : ℝ))) z = 0 →
      z.im ^ 2 ≤ max (B - 2 * t) 0 := by
    intro n
    set m := n + 1
    set a := Real.sqrt (2 * t / (m : ℝ))
    have hm : (0 : ℝ) < m := by positivity
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = 2 * t / m := Real.sq_sqrt (by positivity)
    set Fp : ℕ → ℂ → ℂ := fun N => (Mfun a)^[m] (fun z => ((p N).map (algebraMap ℝ ℂ)).eval z)
    have hlim : ∀ z0 r, TendstoUniformlyOn Fp (fun z => c * G m a z) atTop (closedBall z0 r) := by
      intro z0 r
      have := iter_Mfun_tendsto (a := a) hconv m z0 r
      rwa [iter_Mfun_smul, ← G_eq_iter ha.le] at this
    have hFp : ∀ N, Fp N = fun z => (((op (a ^ 2) ((p N).natDegree + 1))^[m] (p N)).map
        (algebraMap ℝ ℂ)).eval z := fun N => iter_Mfun_poly (p N) (by omega) m
    have hzF : ∀ N z, Fp N z = 0 → z.im ^ 2 ≤ max (B - 2 * t) 0 := by
      intro N z hz
      rw [hFp N] at hz
      have hne := (iter_spec (a ^ 2) ((p N).natDegree + 1) (hp0 N) m).1
      have hmem : z ∈ (((op (a ^ 2) ((p N).natDegree + 1))^[m] (p N)).map (algebraMap ℝ ℂ)).roots :=
        (mem_roots (map_ne_zero' hne)).mpr hz
      have := raizes_iter (hp0 N) (by omega) (pow_pos ha 2) hB0 (hroots N) m z hmem
      rwa [ha2, show (m : ℝ) * (2 * t / m) = 2 * t by field_simp] at this
    have hdiffF : ∀ N, Differentiable ℂ (Fp N) := fun N => by
      rw [hFp N]; exact Polynomial.differentiable _
    have hgd : Differentiable ℂ (fun z => c * G m a z) := (G_differentiable m ha.le).const_mul c
    have hg0 : c * G m a 0 ≠ 0 := mul_ne_zero hc (G_ne_zero_at_zero m ha.le)
    intro z hz
    exact hurwitz_faixa (le_max_right _ _) hdiffF hgd hg0 hlim hzF z (by simp [hz])
  -- passo B: `n → ∞`
  have hB : ∀ z0 r, TendstoUniformlyOn (fun n : ℕ => G (n + 1) (Real.sqrt (2 * t / ((n + 1 : ℕ) : ℝ))))
      (H t) atTop (closedBall z0 r) := by
    intro z0 r
    have h := tendstoUniformlyOn_G ht.le z0 r
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    exact (tendsto_add_atTop_nat 1).eventually (h ε hε)
  exact hurwitz_faixa (le_max_right _ _)
    (fun n => G_differentiable (n + 1) (Real.sqrt_nonneg _)) (H_differentiable t)
    (H_ne_zero_at_zero t) hB hA


end ATK.N6Montagem
#print axioms ATK.N6Montagem.faixa_H_de_aproximantes_general

namespace ATK.N6RealApproximants
open ATK.N6HistoricalCentered ATK.ZeroClasses.Canonico
theorem realPoly_strip_general {B : ℝ} (hB : ∀ p : PosZM, (centered p.val).im ^ 2 ≤ B) (n : ℕ) (z : ℂ)
    (hz : z ∈ ((realPoly n).map (algebraMap ℝ ℂ)).roots) : z.im^2 ≤ B := by
  have hn : (realPoly n).map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (realPoly_nonzero n)
  have h := (Polynomial.mem_roots hn).mp hz
  rw [Polynomial.IsRoot,realPoly_map,complexPoly,Polynomial.eval_prod,Finset.prod_eq_zero_iff] at h
  obtain ⟨p,hp,hz⟩ := h
  rw [eval_factor] at hz
  have hne := centered_nonzero p.val
  have h' : (z/centered p.val)^2 = 1 := by linear_combination -hz
  have he : (z/centered p.val - 1)*(z/centered p.val + 1) = 0 := by
    calc
      _ = (z/centered p.val)^2 - 1 := by ring
      _ = 0 := by rw [h',sub_self]
  rcases mul_eq_zero.mp he with hh|hh
  · have hz' : z = centered p.val := by
      exact (div_eq_iff hne).mp (sub_eq_zero.mp hh) |>.trans (one_mul _)
    rw [hz']
    exact hB p
  · have hv : z/centered p.val = -1 := by linear_combination hh
    have hz' : z = -centered p.val := by
      simpa using (div_eq_iff hne).mp hv
    rw [hz',Complex.neg_im,neg_sq]
    exact hB p


end ATK.N6RealApproximants
#print axioms ATK.N6RealApproximants.realPoly_strip_general
