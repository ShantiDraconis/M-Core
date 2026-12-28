import ATK.N6FiniteFactors
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-! A summable reciprocal-square bound gives locally uniform convergence of
the real quartet polynomials. Identification of the product with H₀ and the
zero multiset with correct multiplicities are separate obligations. -/
noncomputable section
open Complex Polynomial Finset Filter Topology Metric Set
namespace ATK.N6FiniteFactors

theorem quartet_eval_even (ρ z : ℂ) :
    ((quartet ρ).map (algebraMap ℝ ℂ)).eval z =
      (1-z^2*(ρ⁻¹)^2)*(1-z^2*((starRingEnd ℂ) (ρ⁻¹))^2) := by
  rw [quartet,Polynomial.map_mul,Polynomial.eval_mul,pair_eval,pair_eval,inv_neg,map_neg]
  ring

def quartetPerturbation (ρ z : ℂ) : ℂ :=
    ((quartet ρ).map (algebraMap ℝ ℂ)).eval z - 1

theorem quartetPerturbation_bound (ρ z : ℂ) (R : ℝ) (hR : 0 ≤ R) (hz : ‖z‖ ≤ R)
    (hρ : ‖ρ⁻¹‖^2 ≤ 1) :
    ‖quartetPerturbation ρ z‖ ≤ (2*R^2+R^4)*‖ρ⁻¹‖^2 := by
  let u : ℂ := z^2*(ρ⁻¹)^2
  let v : ℂ := z^2*((starRingEnd ℂ) (ρ⁻¹))^2
  let a : ℝ := ‖ρ⁻¹‖^2
  have ha : 0 ≤ a := sq_nonneg _
  have hu : ‖u‖ ≤ R^2*a := by
    unfold u a
    rw [norm_mul,norm_pow,norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _)
  have hv : ‖v‖ ≤ R^2*a := by
    unfold v a
    rw [norm_mul,norm_pow,norm_pow,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _)
  have hR' : 0 ≤ R^2*a := by positivity
  have hprod : ‖u‖*‖v‖ ≤ (R^2*a)*(R^2*a) :=
    mul_le_mul hu hv (norm_nonneg _) hR'
  have hsq : a*a ≤ a := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hρ)]
  have hsq' : R^4*(a*a) ≤ R^4*a := mul_le_mul_of_nonneg_left hsq (by positivity)
  unfold quartetPerturbation
  rw [quartet_eval_even]
  change ‖(1-u)*(1-v)-1‖ ≤ (2*R^2+R^4)*a
  calc
    ‖(1-u)*(1-v)-1‖ = ‖(-u-v)+u*v‖ := by ring_nf
    _ ≤ ‖-u-v‖+‖u*v‖ := norm_add_le _ _
    _ ≤ (‖u‖+‖v‖)+‖u‖*‖v‖ := by
      rw [norm_mul]
      have hh := norm_sub_le (-u) v
      rw [norm_neg] at hh
      linarith
    _ ≤ (2*R^2+R^4)*a := by
      nlinarith only [hu,hv,hprod,hsq']

theorem quartet_uniformly_on_compact (ρ : ℕ → ℂ) (K : Set ℂ) (R : ℝ)
    (hK : IsCompact K) (hR : 0 ≤ R) (hbound : ∀ z ∈ K, ‖z‖ ≤ R)
    (hsum : Summable (fun n => ‖(ρ n)⁻¹‖^2)) :
    TendstoUniformlyOn
      (fun n z => ∏ i ∈ Finset.range n, ((quartet (ρ i)).map (algebraMap ℝ ℂ)).eval z)
      (fun z => ∏' i, ((quartet (ρ i)).map (algebraMap ℝ ℂ)).eval z) atTop K := by
  let F : ℕ → ℂ → ℂ := fun n z => quartetPerturbation (ρ n) z
  have hu : Summable (fun n => (2*R^2+R^4)*‖(ρ n)⁻¹‖^2) := hsum.mul_left _
  have hsmall : ∀ᶠ n in atTop, ‖(ρ n)⁻¹‖^2 ≤ 1 := by
    have h := hsum.tendsto_cofinite_zero.eventually_le_const (show (0:ℝ)<1 by norm_num)
    rwa [Nat.cofinite_eq_atTop] at h
  have hbound' : ∀ᶠ n in atTop, ∀ z ∈ K, ‖F n z‖ ≤ (2*R^2+R^4)*‖(ρ n)⁻¹‖^2 := by
    filter_upwards [hsmall] with n hn z hz
    exact quartetPerturbation_bound _ _ R hR (hbound z hz) hn
  have hcts : ∀ n, ContinuousOn (F n) K := by
    intro n
    unfold F quartetPerturbation
    simp_rw [quartet_eval_even]
    fun_prop
  have H := (hu.hasProdUniformlyOn_nat_one_add hK hbound' hcts).tendstoUniformlyOn_finsetRange
  have hEq : ∀ n z, 1+F n z = ((quartet (ρ n)).map (algebraMap ℝ ℂ)).eval z := by
    intro n z; unfold F quartetPerturbation; ring
  simpa only [hEq] using H


theorem finite_quartets_uniform_disks (ρ : ℕ → ℂ)
    (hsum : Summable (fun n => ‖(ρ n)⁻¹‖^2)) (z0 : ℂ) (r : ℝ) :
    TendstoUniformlyOn
      (fun n z => ((finiteQuartets (Finset.range n) ρ).map (algebraMap ℝ ℂ)).eval z)
      (fun z => ∏' i, ((quartet (ρ i)).map (algebraMap ℝ ℂ)).eval z) atTop (closedBall z0 r) := by
  have hnorm : ∀ z ∈ closedBall z0 r, ‖z‖ ≤ ‖z0‖+max r 0 := by
    intro z hz
    have hdist : ‖z-z0‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
    calc ‖z‖ = ‖(z-z0)+z0‖ := by ring_nf
      _ ≤ ‖z-z0‖+‖z0‖ := norm_add_le _ _
      _ ≤ ‖z0‖+max r 0 := by linarith [le_max_left r 0]
  have H := quartet_uniformly_on_compact ρ (closedBall z0 r) (‖z0‖+max r 0)
    (isCompact_closedBall z0 r) (by positivity) hnorm hsum
  simpa only [finiteQuartets,Polynomial.map_prod,Polynomial.eval_prod] using H

/-- Exact polynomial sequence, nonzero normalisation, strip and uniform
convergence required by N6, conditional only on enumeration and sum. The
identification of the infinite product with c·H0 is still separate. -/
theorem quartet_approximants (ρ : ℕ → ℂ) (hnz : ∀ i, ρ i ≠ 0)
    (hstrip : ∀ i, (ρ i).im^2 ≤ 1/4)
    (hsum : Summable (fun n => ‖(ρ n)⁻¹‖^2)) :
    ∃ p : ℕ → ℝ[X],
      (∀ n, p n ≠ 0) ∧
      (∀ n z, z ∈ ((p n).map (algebraMap ℝ ℂ)).roots → z.im^2 ≤ 1/4) ∧
      (∀ z0 r, TendstoUniformlyOn
        (fun n z => ((p n).map (algebraMap ℝ ℂ)).eval z)
        (fun z => ∏' i, ((quartet (ρ i)).map (algebraMap ℝ ℂ)).eval z) atTop (closedBall z0 r)) := by
  refine ⟨fun n => finiteQuartets (Finset.range n) ρ,?_,?_,?_⟩
  · intro n
    exact finiteQuartets_ne_zero (Finset.range n) ρ
  · intro n z hz
    exact finiteQuartets_roots (Finset.range n) ρ (fun i _ => hnz i) (fun i _ => hstrip i) hz
  · exact finite_quartets_uniform_disks ρ hsum


/-- Use the two-root factor on a degenerate orbit, not the doubled quartet.
The flag and completeness of the enumeration remain explicit. -/
def orbitFactor (isAxis : Bool) (ρ : ℂ) : ℝ[X] :=
  if isAxis then axisPair ρ else quartet ρ

theorem orbit_eval_zero (b : Bool) (ρ : ℂ) :
    ((orbitFactor b ρ).map (algebraMap ℝ ℂ)).eval 0 = 1 := by
  cases b with
  | false => exact quartet_eval_zero ρ
  | true => simp [orbitFactor,axisPair]

theorem orbit_eval_bound (b : Bool) (ρ z : ℂ) (R : ℝ) (hR : 0 ≤ R) (hz : ‖z‖ ≤ R)
    (hρ : ‖ρ⁻¹‖^2 ≤ 1) (haxis : b = true → ρ.re = 0 ∨ ρ.im = 0) :
    ‖((orbitFactor b ρ).map (algebraMap ℝ ℂ)).eval z - 1‖ ≤
      (2*R^2+R^4)*‖ρ⁻¹‖^2 := by
  cases b with
  | false =>
    exact quartetPerturbation_bound ρ z R hR hz hρ
  | true =>
    have hex := axisSq_real (haxis rfl)
    rw [orbitFactor,if_pos rfl,axisPair_eval ρ z hex]
    have ht : (1-z*ρ⁻¹)*(1+z*ρ⁻¹)-1 = -(z^2*(ρ⁻¹)^2) := by ring
    rw [ht,norm_neg,norm_mul,norm_pow,norm_pow]
    have h1 : ‖z‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h2 : R^2 ≤ 2*R^2+R^4 := by nlinarith [sq_nonneg R,sq_nonneg (R^2)]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)

theorem orbit_strip (b : Bool) (ρ z : ℂ) (hnz : ρ ≠ 0) (hstrip : ρ.im^2 ≤ 1/4)
    (haxis : b = true → ρ.re = 0 ∨ ρ.im = 0)
    (hz : ((orbitFactor b ρ).map (algebraMap ℝ ℂ)).eval z = 0) :
    z.im^2 ≤ 1/4 := by
  cases b with
  | false => exact quartet_strip hnz hstrip hz
  | true => exact axisPair_strip hnz (haxis rfl) hstrip hz

theorem orbit_approximants (ρ : ℕ → ℂ) (axis : ℕ → Bool)
    (hnz : ∀ i, ρ i ≠ 0) (hstrip : ∀ i, (ρ i).im^2 ≤ 1/4)
    (haxis : ∀ i, axis i = true → (ρ i).re = 0 ∨ (ρ i).im = 0)
    (hsum : Summable (fun n => ‖(ρ n)⁻¹‖^2)) :
    ∃ p : ℕ → ℝ[X],
      (∀ n, p n ≠ 0) ∧
      (∀ n z, z ∈ ((p n).map (algebraMap ℝ ℂ)).roots → z.im^2 ≤ 1/4) ∧
      (∀ z0 r, TendstoUniformlyOn
        (fun n z => ((p n).map (algebraMap ℝ ℂ)).eval z)
        (fun z => ∏' i, ((orbitFactor (axis i) (ρ i)).map (algebraMap ℝ ℂ)).eval z) atTop (closedBall z0 r)) := by
  let p : ℕ → ℝ[X] := fun n => ∏ i ∈ Finset.range n, orbitFactor (axis i) (ρ i)
  have hzero : ∀ n, ((p n).map (algebraMap ℝ ℂ)).eval 0 = 1 := by
    intro n
    simp only [p,Polynomial.map_prod,Polynomial.eval_prod]
    exact Finset.prod_eq_one fun i _ => orbit_eval_zero _ _
  have hpn : ∀ n, p n ≠ 0 := by
    intro n hn
    have h := hzero n
    rw [hn] at h
    simp at h
  refine ⟨p,hpn,?_,?_⟩
  · intro n z hz
    have hmap : (p n).map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h
      have hh := hzero n
      rw [h] at hh
      simp at hh
    have he := (Polynomial.mem_roots hmap).mp hz
    change ((∏ i ∈ Finset.range n, orbitFactor (axis i) (ρ i)).map (algebraMap ℝ ℂ)).eval z = 0 at he
    rw [Polynomial.map_prod,Polynomial.eval_prod,Finset.prod_eq_zero_iff] at he
    obtain ⟨i,hi,hei⟩ := he
    exact orbit_strip _ _ _ (hnz i) (hstrip i) (haxis i) hei
  · intro z0 r
    let R := ‖z0‖+max r 0
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hnorm : ∀ z ∈ closedBall z0 r, ‖z‖ ≤ R := by
      intro z hz
      have hdist : ‖z-z0‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
      calc ‖z‖ = ‖(z-z0)+z0‖ := by ring_nf
        _ ≤ ‖z-z0‖+‖z0‖ := norm_add_le _ _
        _ ≤ R := by dsimp [R]; linarith [le_max_left r 0]
    let F : ℕ → ℂ → ℂ := fun n z => ((orbitFactor (axis n) (ρ n)).map (algebraMap ℝ ℂ)).eval z - 1
    have hu : Summable (fun n => (2*R^2+R^4)*‖(ρ n)⁻¹‖^2) := hsum.mul_left _
    have hsmall : ∀ᶠ n in atTop, ‖(ρ n)⁻¹‖^2 ≤ 1 := by
      have h := hsum.tendsto_cofinite_zero.eventually_le_const (show (0:ℝ)<1 by norm_num)
      rwa [Nat.cofinite_eq_atTop] at h
    have hb : ∀ᶠ n in atTop, ∀ z ∈ closedBall z0 r, ‖F n z‖ ≤ (2*R^2+R^4)*‖(ρ n)⁻¹‖^2 := by
      filter_upwards [hsmall] with n hn z hz
      exact orbit_eval_bound _ _ _ R hR (hnorm z hz) hn (haxis n)
    have hc : ∀ n, ContinuousOn (F n) (closedBall z0 r) := by
      intro n
      unfold F orbitFactor
      split
      · simp_rw [axisPair_eval _ _ (axisSq_real (haxis n ‹axis n = true›))]
        fun_prop
      · simp_rw [quartet_eval_even]
        fun_prop
    have H := (hu.hasProdUniformlyOn_nat_one_add (isCompact_closedBall z0 r) hb hc).tendstoUniformlyOn_finsetRange
    have hEq : ∀ n z, 1+F n z = ((orbitFactor (axis n) (ρ n)).map (algebraMap ℝ ℂ)).eval z := by
      intro n z; unfold F; ring
    simpa only [p,Polynomial.map_prod,Polynomial.eval_prod,hEq] using H

end ATK.N6FiniteFactors
#print axioms ATK.N6FiniteFactors.quartet_eval_even
#print axioms ATK.N6FiniteFactors.quartetPerturbation_bound
#print axioms ATK.N6FiniteFactors.quartet_uniformly_on_compact

#print axioms ATK.N6FiniteFactors.finite_quartets_uniform_disks
#print axioms ATK.N6FiniteFactors.quartet_approximants

#print axioms ATK.N6FiniteFactors.orbit_eval_zero
#print axioms ATK.N6FiniteFactors.orbit_eval_bound
#print axioms ATK.N6FiniteFactors.orbit_strip
#print axioms ATK.N6FiniteFactors.orbit_approximants
