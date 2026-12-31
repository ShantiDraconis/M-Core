import ATK.BaseRedeCalibre
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Local change in the actual ordered Wilson lattice action. A site update
alters only plaquettes based at that site or a one-direction predecessor.
This estimate is independent of the total lattice volume and uses the
original action even on small periodic lattices, where sites may coincide. -/
namespace ATK.BaseRedeCalibre
open Finset

variable {d L : ℕ} [NeZero L] {G : Type*} [Group G]

theorem plaquette_eq_of_site_perturbation (U V : Elos d L G)
    (s x : Sitio d L) (μ ν : Fin d)
    (h : ∀ y ≠ s, ∀ j, U y j = V y j)
    (hx : x ≠ s) (hμ : x ≠ s-e μ) (hν : x ≠ s-e ν) :
    plaqueta U x μ ν = plaqueta V x μ ν := by
  have hμ' : x+e μ ≠ s := by
    intro he
    apply hμ
    rw [← he, add_sub_cancel_right]
  have hν' : x+e ν ≠ s := by
    intro he
    apply hν
    rw [← he, add_sub_cancel_right]
  simp only [plaqueta, h x hx, h _ hμ', h _ hν']

theorem site_perturbation_action_bound (χ : G → ℝ) (K : ℝ)
    (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U V : Elos d L G) (s : Sitio d L)
    (h : ∀ y ≠ s, ∀ j, U y j = V y j) :
    |wilson χ U-wilson χ V| ≤ 6*K*(d:ℝ)^2 := by
  classical
  let term (x : Sitio d L) (μ ν : Fin d) :=
    (1-χ (plaqueta U x μ ν))-(1-χ (plaqueta V x μ ν))
  have he : wilson χ U-wilson χ V =
      ∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Sitio d L, term x μ ν := by
    unfold wilson term
    simp only [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    apply Finset.sum_congr rfl
    intro μ _
    rw [Finset.sum_comm]
  rw [he]
  have hb (μ ν : Fin d) :
      (∑ x : Sitio d L, |term x μ ν|) ≤ 6*K := by
    calc
      _ ≤ ∑ x : Sitio d L,
          ((if x=s then 2*K else 0) +
           (if x=s-e μ then 2*K else 0) +
           (if x=s-e ν then 2*K else 0)) := by
        apply Finset.sum_le_sum
        intro x _
        have hB : |term x μ ν| ≤ 2*K := by
          have ht : term x μ ν = χ (plaqueta V x μ ν)-χ (plaqueta U x μ ν) := by
            unfold term
            ring
          rw [ht]
          exact (abs_sub _ _).trans (by linarith [hK (plaqueta V x μ ν),hK (plaqueta U x μ ν)])
        have hnonneg (y : Sitio d L) : 0 ≤ (if x=y then 2*K else 0) := by
          split <;> linarith
        by_cases hx : x=s
        · rw [if_pos hx]
          linarith [hnonneg (s-e μ),hnonneg (s-e ν)]
        · rw [if_neg hx]
          by_cases hμ : x=s-e μ
          · rw [if_pos hμ]
            linarith [hnonneg (s-e ν)]
          · rw [if_neg hμ]
            by_cases hν : x=s-e ν
            · rw [if_pos hν]
              linarith
            · rw [if_neg hν]
              have hp := plaquette_eq_of_site_perturbation U V s x μ ν h hx hμ hν
              dsimp [term]
              rw [hp]
              simp
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  calc
    |∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Sitio d L, term x μ ν| ≤
        ∑ μ : Fin d, ∑ ν : Fin d, ∑ x : Sitio d L, |term x μ ν| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun μ _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun ν _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ μ : Fin d, ∑ ν : Fin d, (6*K) :=
      Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hb μ ν
    _ = _ := by simp; ring

theorem local_Wilson_boltzmann_ratio (χ : G → ℝ) (K : ℝ)
    (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U V : Elos d L G) (s : Sitio d L)
    (h : ∀ y ≠ s, ∀ j, U y j = V y j) (β : ℝ) :
    Real.exp (-(|β| * (6*K*(d:ℝ)^2))) ≤
      Real.exp (-β*wilson χ U)/Real.exp (-β*wilson χ V) ∧
    Real.exp (-β*wilson χ U)/Real.exp (-β*wilson χ V) ≤
      Real.exp (|β| * (6*K*(d:ℝ)^2)) := by
  rw [← Real.exp_sub, show -β*wilson χ U - -β*wilson χ V =
    -β*(wilson χ U-wilson χ V) by ring]
  have hB := site_perturbation_action_bound χ K hK0 hK U V s h
  have hp : |-β*(wilson χ U-wilson χ V)| ≤ |β| * (6*K*(d:ℝ)^2) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
  have hP := abs_le.mp hp
  exact ⟨Real.exp_le_exp.mpr hP.1,Real.exp_le_exp.mpr hP.2⟩


/-- Full local assignment at a fixed site, leaving the exterior untouched. -/
def siteUpdate (U : Elos d L G) (s : Sitio d L) (g : Fin d → G) :
    Elos d L G := by
  classical
  exact fun x j => if x=s then g j else U x j

open MeasureTheory
/-- Actual one-site conditional Gibbs weight: its normalized density relative
to a local probability law (in particular product Haar) lies between explicit
exponentials. The normalization integrates ONLY the site variables, so the bound
does not grow with volume. Integrability is the natural law domain condition. -/
theorem local_Wilson_density_bound [MeasurableSpace (Fin d → G)]
    (χ : G → ℝ) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ)
    (μ : Measure (Fin d → G)) [IsProbabilityMeasure μ]
    (hi : Integrable (fun g => Real.exp (-β*wilson χ (siteUpdate U s g))) μ)
    (g : Fin d → G) :
    let w := fun h => Real.exp (-β*wilson χ (siteUpdate U s h))
    let D := |β| * (6*K*(d:ℝ)^2)
    0 < (∫ h, w h ∂μ) ∧
    Real.exp (-D) ≤ w g/(∫ h, w h ∂μ) ∧
    w g/(∫ h, w h ∂μ) ≤ Real.exp D := by
  classical
  let w := fun h => Real.exp (-β*wilson χ (siteUpdate U s h))
  let D := |β| * (6*K*(d:ℝ)^2)
  change (0 < (∫ h, w h ∂μ)) ∧
    Real.exp (-D) ≤ w g/(∫ h, w h ∂μ) ∧ _ 
  have hpos (h : Fin d → G) : 0 < w h := Real.exp_pos _
  have hratio (q : Fin d → G) : Real.exp (-D) ≤ w q/w g ∧ w q/w g ≤ Real.exp D := by
    apply local_Wilson_boltzmann_ratio χ K hK0 hK _ _ s _ β
    intro y hy j
    simp [siteUpdate,hy]
  have hlo (q : Fin d → G) : Real.exp (-D)*w g ≤ w q :=
    (le_div_iff₀ (hpos g)).mp (hratio q).1
  have hhi (q : Fin d → G) : w q ≤ Real.exp D*w g :=
    (div_le_iff₀ (hpos g)).mp (hratio q).2
  have hL := integral_mono (μ := μ) (integrable_const (Real.exp (-D)*w g)) hi hlo
  have hH := integral_mono (μ := μ) hi (integrable_const (Real.exp D*w g)) hhi
  have hm : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [integral_const,hm,one_smul] at hL
  rw [integral_const,hm,one_smul] at hH
  have hZ : 0 < ∫ h, w h ∂μ := (mul_pos (Real.exp_pos (-D)) (hpos g)).trans_le hL
  refine ⟨hZ,(le_div_iff₀ hZ).mpr ?_,(div_le_iff₀ hZ).mpr ?_⟩
  · have hz := mul_le_mul_of_nonneg_left hH (Real.exp_pos (-D)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hz
  · have hz := mul_le_mul_of_nonneg_left hL (Real.exp_pos D).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hz


/-- If the local coupling tends to zero this gives an explicit uniform density
error from the Haar local law. The lower-tail sign is preserved in the
preceding two-sided theorem. -/
theorem local_Wilson_density_deviation [MeasurableSpace (Fin d → G)]
    (χ : G → ℝ) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ g, |χ g| ≤ K)
    (U : Elos d L G) (s : Sitio d L) (β : ℝ)
    (μ : Measure (Fin d → G)) [IsProbabilityMeasure μ]
    (hi : Integrable (fun g => Real.exp (-β*wilson χ (siteUpdate U s g))) μ)
    (g : Fin d → G) :
    let w := fun h => Real.exp (-β*wilson χ (siteUpdate U s h))
    |w g/(∫ h, w h ∂μ)-1| ≤ Real.exp (|β| * (6*K*(d:ℝ)^2))-1 := by
  let D := |β| * (6*K*(d:ℝ)^2)
  let w := fun h => Real.exp (-β*wilson χ (siteUpdate U s h))
  change |w g/(∫ h, w h ∂μ)-1| ≤ Real.exp D-1
  have ⟨hZ,hL,hH⟩ := local_Wilson_density_bound χ K hK0 hK U s β μ hi g
  change Real.exp (-D) ≤ w g/(∫ h, w h ∂μ) at hL
  change w g/(∫ h, w h ∂μ) ≤ Real.exp D at hH
  have hsum : 2 ≤ Real.exp D+Real.exp (-D) := by
    have h1 := Real.add_one_le_exp D
    have h2 := Real.add_one_le_exp (-D)
    linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms local_Wilson_density_deviation
#print axioms local_Wilson_density_bound
#print axioms plaquette_eq_of_site_perturbation
#print axioms site_perturbation_action_bound
#print axioms local_Wilson_boltzmann_ratio
end ATK.BaseRedeCalibre
