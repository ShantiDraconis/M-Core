import ATK.NSSmallDataO3
open MeasureTheory Real Set
open ATK.LigacaoNS ATK.NSEnergia ATK.NSEquacao ATK.NSContinua ATK.NSFourierBase
  ATK.NSPicard ATK.NSRegular
namespace ATK.NSEnstrThreshold

/-- A freely chosen length scale r gives the genuine, scale-sensitive
smallness inequality at the threshold Q1=E. r=1 recovers the previous
sufficient condition. All quantities refer to the actual Fourier solution. -/
theorem derivative_negative_at_boundary {c T E A r : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t ∈ Icc 0 T) (hE : 0 < E)
    (hA : 0 < A) (hr : 0 < r) (hscale : A ≤ r^2 * E)
    (hsmall : 32 * π^2 * (I₁+1) * r * E < c^2)
    (hQ0 : Q 0 (fun ξ => v (ξ,t)) ≤ A)
    (hQ1 : Q 1 (fun ξ => v (ξ,t)) = E) :
    (∫ ξ, ‖ξ‖^(2*1) * (2 * inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) < 0 := by
  let f := fun ξ => v (ξ,t)
  let q0 := Q 0 f
  let q2 := Q 2 f
  let L := L1 f
  obtain ⟨C,hC⟩ := h.pesos_slice ht 4
  have hCS := ATK.NSSmallDataO3.q1_sq_le (h.cont_slice ht) hC
  change Q 1 f ^ 2 ≤ q0 * q2 at hCS
  change Q 1 f = E at hQ1
  change q0 ≤ A at hQ0
  rw [hQ1] at hCS
  have hq2 := Q_nonneg 2 f
  have hCS' : E^2 ≤ A*q2 := hCS.trans (mul_le_mul_of_nonneg_right hQ0 hq2)
  have hq2pos : 0 < q2 := by
    by_contra! hn
    have hz : q2 = 0 := le_antisymm hn hq2
    rw [hz, mul_zero] at hCS'
    nlinarith
  have hA2 : A^2 ≤ (r^2*E)^2 := pow_le_pow_left₀ hA.le hscale 2
  have hAq : A ≤ r^4*q2 := by
    have h1 : A*A ≤ A*(r^4*q2) := calc
      A*A = A^2 := by ring
      _ ≤ (r^2*E)^2 := hA2
      _ = r^4*E^2 := by ring
      _ ≤ r^4*(A*q2) := mul_le_mul_of_nonneg_left hCS' (by positivity)
      _ = A*(r^4*q2) := by ring
    by_contra! hn
    have hh := mul_lt_mul_of_pos_left hn hA
    exact (not_lt_of_ge h1) hh
  have hL0 := L1_sq_le (h.cont_slice ht) hC hr
  change L^2 ≤ (r^3)⁻¹ * (I₁+1) * (q0+r^4*q2) at hL0
  have hI := I₁_nonneg
  have hL : L^2 ≤ 2*(I₁+1)*r*q2 := calc
    _ ≤ (r^3)⁻¹*(I₁+1)*(q0+r^4*q2) := hL0
    _ ≤ (r^3)⁻¹*(I₁+1)*(2*(r^4*q2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [hQ0.trans hAq]
    _ = 2*(I₁+1)*r*q2 := by field_simp
  have hD := ATK.NSSmallDataO3.derivative_bound h ht
  change _ ≤ -c*q2 + 16*π^2*L^2*Q 1 f/c at hD
  rw [hQ1] at hD
  have hc := h.hc
  have hnonlin : 16*π^2*L^2*E/c < c*q2 := by
    apply (div_lt_iff₀ hc).2
    have hle : 16*π^2*L^2*E ≤ 32*π^2*(I₁+1)*r*E*q2 := by
      calc
        _ = (16*π^2*E)*L^2 := by ring
        _ ≤ (16*π^2*E)*(2*(I₁+1)*r*q2) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
        _ = _ := by ring
    have hlt := mul_lt_mul_of_pos_right hsmall hq2pos
    calc
      _ ≤ 32*π^2*(I₁+1)*r*E*q2 := hle
      _ < c^2*q2 := hlt
      _ = c*q2*c := by ring
  linarith
end ATK.NSEnstrThreshold
#print axioms ATK.NSEnstrThreshold.derivative_negative_at_boundary
