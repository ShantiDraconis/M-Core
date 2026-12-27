import ATK.N6RealApproximants
import ATK.N6Montagem

open Complex Filter Topology Metric Set
namespace ATK.N6TerminalReplay
open ATK.N6HistoricalCentered ATK.N6RealApproximants ATK.BaseRiemannXi

theorem H0_normalized_product (z : ℂ) :
    (∏' p : PosZM, (1-(z/centered p.val)^2)) =
      (2 / riemannXi (1/2)) * ATK.DBN.H 0 z := by
  rw [ATK.DBN.H_zero, ATK.XiTP.gXi, mul_comm z I, H0_coordinate_product]
  field_simp [xi_half_ne_zero]
  rw [mul_div_cancel_right₀ _ xi_half_ne_zero]

theorem N6 : (1/8 : ℝ) ∈ ATK.DBN.S := by
  apply ATK.N6Montagem.S_nonempty_de_aproximantes realPoly (2 / riemannXi (1/2))
    (div_ne_zero two_ne_zero xi_half_ne_zero) realPoly_nonzero realPoly_strip
  intro z0 r
  simpa only [H0_normalized_product] using realPoly_uniform z0 r

theorem S_nonempty : ATK.DBN.S.Nonempty := ⟨1/8,N6⟩


/-- Replay the exact original consumer, discharging only its nonemptiness premise.
The lower boundedness, closedness, upward closure, and Lambda ≤ 0 remain explicit. -/
theorem original_consumer (hb : BddBelow ATK.DBN.S) (hcl : IsClosed ATK.DBN.S)
    (hup : ∀ s ∈ ATK.DBN.S, ∀ t, s ≤ t → t ∈ ATK.DBN.S)
    (hΛ : ATK.DBN.Lambda ≤ 0) : RiemannHypothesis :=
  ATK.DBN.rh_of_Lambda_le_zero S_nonempty hb hcl hup hΛ

theorem upper_ray (t : ℝ) (ht : 1/8 ≤ t) : t ∈ ATK.DBN.S := by
  intro z hz
  have hconv : ∀ z0 r, TendstoUniformlyOn
      (fun n z => ((realPoly n).map (algebraMap ℝ ℂ)).eval z)
      (fun z => (2 / riemannXi (1/2))*ATK.DBN.H 0 z) atTop (closedBall z0 r) :=
    fun z0 r => by simpa only [H0_normalized_product] using realPoly_uniform z0 r
  have h := ATK.N6Montagem.faixa_H_de_aproximantes realPoly (2 / riemannXi (1/2))
    (div_ne_zero two_ne_zero xi_half_ne_zero) realPoly_nonzero realPoly_strip hconv
    (by linarith : 0 < t) z hz
  have ht' : 1/4 - 2*t ≤ 0 := by linarith
  rw [max_eq_right ht'] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h (sq_nonneg _))

theorem Lambda_le_one_eighth (hb : BddBelow ATK.DBN.S) :
    ATK.DBN.Lambda ≤ 1/8 := csInf_le hb N6

end ATK.N6TerminalReplay
#print axioms ATK.N6TerminalReplay.H0_normalized_product
#print axioms ATK.N6TerminalReplay.N6
#print axioms ATK.N6TerminalReplay.S_nonempty

#print axioms ATK.N6TerminalReplay.original_consumer
#print axioms ATK.N6TerminalReplay.upper_ray
#print axioms ATK.N6TerminalReplay.Lambda_le_one_eighth
