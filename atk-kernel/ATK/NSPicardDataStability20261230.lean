import ATK.NSPicard
set_option autoImplicit false
open MeasureTheory Real Filter Topology
open scoped BoundedContinuousFunction
open ATK.LigacaoNS (E3)
open ATK.NSFourierBase
namespace ATK.NSPicard

theorem dist_Φ_data_le (D E : Dado) {T M : ℝ} (hT : 0 ≤ T)
    (hc : D.c = E.c) (hM : Cota 4 M (D.v₀ - E.v₀)) (F : X) :
    dist (Φ D hT F) (Φ E hT F) ≤ M := by
  rw [BoundedContinuousFunction.dist_le hM.nonneg]
  intro p
  rw [Φ_apply, Φ_apply, dist_eq_norm]
  have he : Φfun D T F p - Φfun E T F p =
      (1+‖p.1‖)^4 • (hk D.c p.1 (clamp T p.2) • (D.v₀ p.1-E.v₀ p.1)) := by
    unfold Φfun duh
    rw [← hc, ← smul_sub, add_sub_add_right_eq_sub, ← smul_sub]
  rw [he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_pos (hk_pos _ _ _)]
  calc
    (1+‖p.1‖)^4 * (hk D.c p.1 (clamp T p.2) * ‖D.v₀ p.1-E.v₀ p.1‖) =
      hk D.c p.1 (clamp T p.2) * (‖D.v₀ p.1-E.v₀ p.1‖*(1+‖p.1‖)^4) := by ring
    _ ≤ 1*M := mul_le_mul (hk_le_one D.hc.le (clamp_nonneg _ _) _)
      (hM p.1) (by positivity) zero_le_one
    _ = M := one_mul _

theorem fixedpoint_data_stability (D E : Dado) {T M R : ℝ} (hT : 0≤T)
    (hc : D.c = E.c) (hM : Cota 4 M (D.v₀-E.v₀))
    (hδ : 128*π*Kp 4*R*sqrt (T/D.c) ≤ 1/2)
    {F H : X} (hF : ‖F‖≤R) (hH : ‖H‖≤R)
    (hf : Φ D hT F = F) (hh : Φ E hT H = H) : dist F H ≤ 2*M := by
  have hk := Kp_nonneg 4
  have hq : 2*π*(32*Kp 4*(‖F‖+‖H‖))*sqrt (T/D.c) ≤ 1/2 := by
    calc
      _ ≤ 2*π*(32*Kp 4*(R+R))*sqrt (T/D.c) := by gcongr
      _ = 128*π*Kp 4*R*sqrt (T/D.c) := by ring
      _ ≤ 1/2 := hδ
  have h1 := (dist_Φ_le D hT F H).trans (mul_le_mul_of_nonneg_right hq dist_nonneg)
  have h2 := dist_Φ_data_le D E hT hc hM H
  have h3 := dist_triangle (Φ D hT F) (Φ D hT H) (Φ E hT H)
  rw [hf] at h1
  rw [hh] at h2
  rw [hf,hh] at h3
  linarith

noncomputable def scaleDado (D : Dado) (a : ℝ) : Dado where
  c := D.c
  hc := D.hc
  v₀ := fun ξ => a • D.v₀ ξ
  cont := D.cont.const_smul a
  M₀ := |a| * D.M₀
  cota := by
    intro ξ
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ = |a| *(‖D.v₀ ξ‖*(1+‖ξ‖)^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (D.cota ξ) (abs_nonneg _)

theorem scaleDado_diff (D : Dado) (a : ℝ) :
    Cota 4 (|1-a| * D.M₀) (D.v₀-(scaleDado D a).v₀) := by
  intro ξ
  change ‖D.v₀ ξ-a • D.v₀ ξ‖*(1+‖ξ‖)^4 ≤ |1-a| * D.M₀
  rw [show D.v₀ ξ-a • D.v₀ ξ=(1-a) • D.v₀ ξ by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  calc
    _ = |1-a| *(‖D.v₀ ξ‖*(1+‖ξ‖)^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (D.cota ξ) (abs_nonneg _)

theorem sol_change_data {D E : Dado} {T : ℝ} {v : E3×ℝ→C3}
    (hc : D.c=E.c) (hv₀ : D.v₀=E.v₀) (h : Sol D T v) : Sol E T v :=
  ⟨h.cont,h.cota,fun p => by simpa only [duh,hc,hv₀] using h.duhamel p⟩

#print axioms dist_Φ_data_le
#print axioms fixedpoint_data_stability
#print axioms scaleDado
#print axioms scaleDado_diff
#print axioms sol_change_data
end ATK.NSPicard
