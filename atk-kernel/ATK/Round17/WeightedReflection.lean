import ATK.Round17.WeightedBohrLandau
import ATK.ZeroClasses.JensenLocal
import Mathlib.Analysis.Calculus.Deriv.Star
open Complex ComplexConjugate Set Filter Topology
namespace ATK.Round17

/-- All iterated derivatives of zeta respect conjugation, with Lean's total derivative. -/
theorem iteratedDeriv_zeta_conj (k : ℕ) :
    conj ∘ iteratedDeriv k riemannZeta ∘ conj = iteratedDeriv k riemannZeta := by
  induction k with
  | zero =>
    ext z
    simp [riemannZeta_conj]
  | succ k ih =>
    rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]

theorem zeta_order_conj (z : ℂ) (hz : z ≠ 1) :
    analyticOrderNatAt riemannZeta (conj z) = analyticOrderNatAt riemannZeta z := by
  have hzc : conj z ≠ 1 := by
    intro h
    apply hz
    simpa using congrArg conj h
  have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hz)
  have hac : AnalyticAt ℂ riemannZeta (conj z) := analyticOn_riemannZeta _ (by simpa using hzc)
  have hfin := ATK.BLJensen.zeta_order_ne_top hz
  have hfin' := ATK.BLJensen.zeta_order_ne_top hzc
  let n := analyticOrderNatAt riemannZeta z
  have ho : analyticOrderAt riemannZeta z = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  obtain ⟨h0, hn⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp ho
  have h : ∀ j, iteratedDeriv j riemannZeta (conj z) = conj (iteratedDeriv j riemannZeta z) := by
    intro j
    have e := congrFun (iteratedDeriv_zeta_conj j) (conj z)
    simpa using e.symm
  have ho' : analyticOrderAt riemannZeta (conj z) = (n : ℕ∞) :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hac).mpr
      ⟨fun k hk => by rw [h, h0 k hk, map_zero], by rw [h]; exact (map_ne_zero _).mpr hn⟩
  exact_mod_cast (Nat.cast_analyticOrderNatAt hfin').trans ho'

open ATK.ZetaSimetria ATK.BohrLandau
theorem weight_torcao {z : ℂ} (hz : z ∈ Z) : weight (torcao z) = weight z := by
  have hz1 : z ≠ 1 := by intro h; rw [h] at hz; exact (by simpa using hz.2.2 : False)
  have hc0 : 0 < (conj z).re := by simpa using hz.2.1
  have hc1 : (conj z).re < 1 := by simpa using hz.2.2
  unfold weight torcao
  rw [ATK.ZeroClasses.JensenLocal.ordemNat_zeta_reflexao hc0 hc1, zeta_order_conj z hz1]

noncomputable def weightedLeft (σ T : ℝ) : ℝ :=
  ∑ ρ ∈ ((todos_finite T).subset (esquerda_subset σ T)).toFinset, weight ρ

theorem weighted_reflection (δ T : ℝ) :
    weightedRight (1/2 + δ) T = weightedLeft (1/2 - δ) T := by
  classical
  unfold weightedRight weightedLeft
  apply Finset.sum_bij (fun z _ => torcao z)
  · intro z hz
    simp only [Set.Finite.mem_toFinset] at hz ⊢
    obtain ⟨hz, hre, h0, hT⟩ := hz
    exact ⟨torcao_mem_Z hz, by rw [re_torcao]; linarith, by rw [ATK.EixoDeslocado.im_torcao]; exact h0, by rw [ATK.EixoDeslocado.im_torcao]; exact hT⟩
  · intro a ha b hb hab
    exact ATK.BohrLandau.torcao_injective hab
  · intro b hb
    simp only [Set.Finite.mem_toFinset] at hb
    obtain ⟨hz, hre, h0, hT⟩ := hb
    refine ⟨torcao b, ?_, ATK.BohrLandau.torcao_torcao b⟩
    simp only [Set.Finite.mem_toFinset]
    exact ⟨torcao_mem_Z hz, by rw [re_torcao]; linarith, by rw [ATK.EixoDeslocado.im_torcao]; exact h0, by rw [ATK.EixoDeslocado.im_torcao]; exact hT⟩
  · intro z hz
    simp only [Set.Finite.mem_toFinset] at hz
    exact (weight_torcao hz.1).symm

theorem weighted_exterior_density (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun T : ℝ =>
      (weightedRight (1/2 + δ) T + weightedLeft (1/2 - δ) T) / (ATK.FechamentoO1.N T : ℝ))
      atTop (𝓝 0) := by
  have h := weighted_right_density δ hδ
  convert h.add h using 1
  · ext T
    rw [← weighted_reflection δ T, add_div]
  · simp

end ATK.Round17
#print axioms ATK.Round17.iteratedDeriv_zeta_conj
#print axioms ATK.Round17.zeta_order_conj
#print axioms ATK.Round17.weight_torcao
#print axioms ATK.Round17.weighted_reflection
#print axioms ATK.Round17.weighted_exterior_density
