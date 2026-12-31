import ATK.XiNegativePressureLp20261231

/-!
Exact bilateral extension for round 536; no independent universal integrability claim.
The bilateral domain consists of horizontal compact intervals lying entirely
in either connected component of the external critical strip.
-/
open Complex Filter Topology Set Metric MeasureTheory
open scoped Real
namespace ATK.XiOrientedMultiplicity
open ATK.ClosedMath.Jensen (xiE xiE_um_menos)
open ATK.XiAnalitica (analyticAt_xiE rh_iff_xiE_direita)

theorem rh_iff_horizontal_pressure_lp_bilateral {p : ℝ} (hp : 1 ≤ p) :
    RiemannHypothesis ↔ ∀ t a b : ℝ,
      0 < a → a ≤ b → b < 1 → (b < 1/2 ∨ 1/2 < a) →
      IntervalIntegrable (fun σ => horizontalPressure t σ ^ p) volume a b := by
  constructor
  · intro h t a b ha hab hb hside
    have hC : ContinuousOn (fun σ => horizontalPressure t σ ^ p) (uIcc a b) := by
      rw [uIcc_of_le hab]
      intro σ hσ
      have hre : ((σ:ℂ)+(t:ℂ)*I).re = σ := by simp [Complex.mul_re]
      have hz : xiE ((σ:ℂ)+(t:ℂ)*I) ≠ 0 := by
        rcases hside with hl | hr
        · have hs : 1/2 < (1 - ((σ:ℂ)+(t:ℂ)*I)).re := by
            rw [Complex.sub_re, Complex.one_re, hre]
            linarith [hσ.2]
          have hn := rh_iff_xiE_direita.mp h _ hs
          intro hzero
          exact hn ((xiE_um_menos _).trans hzero)
        · have hs : 1/2 < ((σ:ℂ)+(t:ℂ)*I).re := by
            rw [hre]
            linarith [hσ.1]
          exact rh_iff_xiE_direita.mp h _ hs
      have hL := continuous_logDeriv_re (analyticAt_xiE _) hz
      have hN : ContinuousAt (fun w => negativePressure xiE w) ((σ:ℂ)+(t:ℂ)*I) := by
        unfold negativePressure
        exact hL.neg.max continuousAt_const
      have hline : Continuous fun s : ℝ => (s:ℂ)+(t:ℂ)*I := by fun_prop
      have hcomp : ContinuousAt (horizontalPressure t) σ := by
        unfold horizontalPressure
        exact hN.comp (f := fun s : ℝ => (s:ℂ)+(t:ℂ)*I) (x:=σ) hline.continuousAt
      exact (hcomp.rpow_const (Or.inr (by linarith : 0≤p))).continuousWithinAt
    exact hC.intervalIntegrable
  · intro huv
    apply (rh_iff_horizontal_pressure_lp hp).mpr
    intro t a b ha hab hb
    exact huv t a b (by linarith) hab hb (Or.inr ha)

#print axioms rh_iff_horizontal_pressure_lp_bilateral
end ATK.XiOrientedMultiplicity
