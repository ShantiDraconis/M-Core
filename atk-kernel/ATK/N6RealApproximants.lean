import ATK.N6HistoricalCentered
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.Polynomial

open Complex Polynomial Finset Filter Topology Metric Set
open scoped ComplexConjugate
noncomputable section
namespace ATK.N6RealApproximants
open ATK.N6HistoricalCentered ATK.ZeroClasses.Canonico

def cutoff (n : ℕ) : Finset PosZM := (simT n).subtype (fun p => 0 < (rho p).im)

theorem mem_cutoff (n : ℕ) (p : PosZM) : p ∈ cutoff n ↔ (rho p.val).im ≤ n := by
  classical
  unfold cutoff simT
  rw [Finset.mem_subtype,Finset.mem_sigma,Finset.mem_subtype,Set.Finite.mem_toFinset]
  simp only [ATK.FechamentoO1.zerosSim,Set.mem_setOf_eq,Finset.mem_univ,and_true]
  have hp0 : 0 < (p.val.1.val : ℂ).im := p.property
  rw [abs_of_pos hp0]
  exact ⟨fun h => h.2,fun h => ⟨p.val.1.property,h⟩⟩

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro n m h p hp
    exact (mem_cutoff m p).mpr ((mem_cutoff n p).mp hp |>.trans (by exact_mod_cast h))
  · intro p
    obtain ⟨n,hn⟩ := exists_nat_gt (rho p.val).im
    exact ⟨n,(mem_cutoff n p).mpr hn.le⟩

theorem cutoff_symmetry (n : ℕ) :
    (cutoff n).map positiveTwist.toEmbedding = cutoff n := by
  classical
  ext p
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [mem_cutoff] at hq ⊢
    change (rho (twist q.val)).im ≤ _
    rwa [twist_preserves_height]
  · intro hp
    refine ⟨positiveTwist.symm p,?_,positiveTwist.apply_symm_apply p⟩
    rw [mem_cutoff] at hp ⊢
    have hh := twist_preserves_height (positiveTwist.symm p).val
    have he : twist (positiveTwist.symm p).val = p.val :=
      congrArg Subtype.val (positiveTwist.apply_symm_apply p)
    rw [he] at hh
    rwa [← hh]

def factor (w : ℂ) : ℂ[X] := 1 - C ((w⁻¹)^2) * X^2

theorem eval_factor (w z : ℂ) : (factor w).eval z = 1-(z/w)^2 := by
  simp [factor,div_eq_mul_inv]
  ring

def complexPoly (n : ℕ) : ℂ[X] :=
  ∏ p ∈ cutoff n, factor (centered p.val)

theorem conjugate_poly (n : ℕ) :
    (complexPoly n).map (starRingEnd ℂ) = complexPoly n := by
  classical
  unfold complexPoly
  rw [Polynomial.map_prod]
  calc
    (∏ p ∈ cutoff n, (factor (centered p.val)).map (starRingEnd ℂ)) =
      ∏ p ∈ cutoff n, factor (centered (positiveTwist p).val) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [positiveTwist_centered]
        simp [factor,map_inv₀]
    _ = ∏ p ∈ (cutoff n).map positiveTwist.toEmbedding, factor (centered p.val) := by
      rw [Finset.prod_map]
      rfl
    _ = _ := by rw [cutoff_symmetry]

theorem real_coeff (p : ℂ[X]) (hp : p.map (starRingEnd ℂ) = p) (i : ℕ) :
    ((p.coeff i).re : ℂ) = p.coeff i := by
  have h := congrArg (fun q : ℂ[X] => q.coeff i) hp
  rw [coeff_map] at h
  apply Complex.ext
  · simp
  · have hh := congrArg Complex.im h
    simp at hh
    simp
    linarith

def realPoly (n : ℕ) : ℝ[X] :=
  (complexPoly n).sum fun i a => C a.re * X^i

theorem realPoly_map (n : ℕ) :
    (realPoly n).map (algebraMap ℝ ℂ) = complexPoly n := by
  classical
  unfold realPoly Polynomial.sum
  rw [Polynomial.map_sum]
  conv_rhs => rw [← Polynomial.sum_C_mul_X_pow_eq (complexPoly n),Polynomial.sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
  rw [show algebraMap ℝ ℂ ((complexPoly n).coeff i).re =
      (complexPoly n).coeff i from real_coeff _ (conjugate_poly n) i]

theorem realPoly_nonzero (n : ℕ) : realPoly n ≠ 0 := by
  intro h
  have hh := congrArg (fun p : ℝ[X] => (p.map (algebraMap ℝ ℂ)).eval 0) h
  rw [realPoly_map] at hh
  rw [complexPoly,Polynomial.eval_prod] at hh
  simp [eval_factor] at hh

theorem realPoly_strip (n : ℕ) (z : ℂ)
    (hz : z ∈ ((realPoly n).map (algebraMap ℝ ℂ)).roots) : z.im^2 ≤ 1/4 := by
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
    exact centered_strip p.val
  · have hv : z/centered p.val = -1 := by linear_combination hh
    have hz' : z = -centered p.val := by
      simpa using (div_eq_iff hne).mp hv
    rw [hz',Complex.neg_im,neg_sq]
    exact centered_strip p.val

theorem realPoly_uniform (z0 : ℂ) (r : ℝ) :
    TendstoUniformlyOn
      (fun n z => ((realPoly n).map (algebraMap ℝ ℂ)).eval z)
      (fun z => ∏' p : PosZM, (1-(z/centered p.val)^2))
      atTop (closedBall z0 r) := by
  let R := ‖z0‖+max r 0
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hnorm : ∀ z ∈ closedBall z0 r, ‖z‖ ≤ R := by
    intro z hz
    have hdist : ‖z-z0‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hz
    calc ‖z‖ = ‖(z-z0)+z0‖ := by ring_nf
      _ ≤ ‖z-z0‖+‖z0‖ := norm_add_le _ _
      _ ≤ R := by dsimp [R]; linarith [le_max_left r 0]
  let F : PosZM → ℂ → ℂ := fun p z => -(z/centered p.val)^2
  have hu : Summable (fun p : PosZM => R^2*‖(centered p.val)⁻¹‖^2) :=
    pos_centered_summable.mul_left _
  have hb : ∀ᶠ p : PosZM in cofinite, ∀ z ∈ closedBall z0 r,
      ‖F p z‖ ≤ R^2*‖(centered p.val)⁻¹‖^2 := by
    apply Filter.Eventually.of_forall
    intro p z hz
    simp only [F,norm_neg,norm_pow,div_eq_mul_inv,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz) 2) (sq_nonneg _)
  have hc : ∀ p : PosZM, ContinuousOn (F p) (closedBall z0 r) := by
    intro p
    unfold F
    fun_prop
  have hh := (hu.hasProdUniformlyOn_one_add (isCompact_closedBall z0 r) hb hc).tendstoUniformlyOn
  have hc' : TendstoUniformlyOn
      (fun n z => ∏ p ∈ cutoff n, (1+F p z))
      (fun z => ∏' p, (1+F p z)) atTop (closedBall z0 r) :=
    fun u hu => cutoff_tendsto.eventually (hh u hu)
  simpa only [realPoly_map,complexPoly,Polynomial.eval_prod,eval_factor,F,sub_eq_add_neg] using hc'

end ATK.N6RealApproximants
#print axioms ATK.N6RealApproximants.cutoff_tendsto
#print axioms ATK.N6RealApproximants.conjugate_poly
#print axioms ATK.N6RealApproximants.realPoly_map
#print axioms ATK.N6RealApproximants.realPoly_nonzero
#print axioms ATK.N6RealApproximants.realPoly_strip
#print axioms ATK.N6RealApproximants.realPoly_uniform
