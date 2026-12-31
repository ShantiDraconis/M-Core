import ATK.ClayDBNExact54
import ATK.N6GeneralStrip54
open Complex Filter Topology Metric Set Polynomial
noncomputable section
namespace ATK.ClayDBNExact54
open ClayRiemannProof.Fronteira
open ATK.N6HistoricalCentered ATK.N6RealApproximants ATK.ZeroClasses.Canonico ATK.BaseRiemannXi

theorem centered_H0_zero (p : ZM) : ATK.DBN.H 0 (centered p) = 0 := by
  have h0 : 0 < (rho p).re := p.1.property.2.1
  have h1 : (rho p).re < 1 := p.1.property.2.2
  have hne : rho p ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at h1
    exact (lt_irrefl _ h1)
  have hz : riemannZeta (rho p) = 0 := p.1.property.1
  have hx := (riemannXi_eq_zero_iff h0 hne).mpr hz
  rw [ATK.DBN.H_zero, ATK.XiTP.gXi]
  have he : (1 / 2 : ℂ) + centered p * I = rho p := by
    unfold centered
    calc
      _ = (1 / 2 : ℂ) - (rho p - 1 / 2) * (I * I) := by ring
      _ = rho p := by rw [I_mul_I]; ring
  rw [he,hx,zero_div]

theorem standard_strip_general : ClayRiemannProof.Parametro.DeBruijnFaixa := by
  intro Δ hΔ hroot t ht z hz
  by_cases ht0 : t = 0
  · subst t
    have hh := hroot z hz
    have hb := abs_nonneg z.im
    have hs : z.im^2 ≤ Δ^2 := by nlinarith [sq_abs z.im, mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hΔ hb)]
    simpa [max_eq_left (sq_nonneg Δ)] using hs
  · have hp : ∀ p : PosZM, (centered p.val).im ^ 2 ≤ (Δ/2)^2 := by
      intro p
      have hstd : H 0 (2 * centered p.val) = 0 := by
        rw [ATK.N7ClayBridgeReplay.H_eq, ATK.TransporteDBN.H_escala, zero_div]
        rw [show 2 * centered p.val / 2 = centered p.val by ring, centered_H0_zero, zero_div]
      have hh := hroot _ hstd
      have him : (2 * centered p.val).im = 2 * (centered p.val).im := by simp [Complex.mul_im]
      rw [him, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
      have hle : |(centered p.val).im| ≤ Δ/2 := by linarith
      nlinarith [sq_abs ((centered p.val).im), mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (show 0 ≤ Δ/2 by positivity) (abs_nonneg (centered p.val).im))]
    have hconv : ∀ z0 r, TendstoUniformlyOn
        (fun n z => ((realPoly n).map (algebraMap ℝ ℂ)).eval z)
        (fun z => (2 / riemannXi (1/2))*ATK.DBN.H 0 z) atTop (closedBall z0 r) :=
      fun z0 r => by simpa only [ATK.N6TerminalReplay.H0_normalized_product] using realPoly_uniform z0 r
    have hz' : ATK.DBN.H (t/4) (z/2) = 0 := by
      rw [ATK.N7ClayBridgeReplay.H_eq, ATK.TransporteDBN.H_escala] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
    have hh := ATK.N6Montagem.faixa_H_de_aproximantes_general (B := (Δ/2)^2)
      (sq_nonneg _) realPoly (2/riemannXi (1/2))
      (div_ne_zero two_ne_zero xi_half_ne_zero) realPoly_nonzero
      (realPoly_strip_general hp) hconv (div_pos (lt_of_le_of_ne ht (Ne.symm ht0)) (by norm_num)) (z/2) hz'
    have him : (z/2).im = z.im / 2 := by simp
    rw [him] at hh
    rcases le_total (Δ^2 - 2*t) 0 with h | h
    · rw [max_eq_right h]
      have h' : (Δ/2)^2 - 2*(t/4) ≤ 0 := by nlinarith
      rw [max_eq_right h'] at hh
      nlinarith
    · rw [max_eq_left h]
      have h' : 0 ≤ (Δ/2)^2 - 2*(t/4) := by nlinarith
      rw [max_eq_left h'] at hh
      nlinarith

theorem original_consumer : deBruijnNewman ≤ 1/2 :=
  ClayRiemannProof.Parametro.de_bruijn_meio H0_exact standard_strip_general

#print axioms centered_H0_zero
#print axioms standard_strip_general
#print axioms original_consumer
end ATK.ClayDBNExact54
