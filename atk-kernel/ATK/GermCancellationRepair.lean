import ATK.ComplexOrientedGermRepair
import Mathlib.Analysis.Calculus.LogDeriv

open Filter Topology Set
namespace ATK.GermCancellationRepair

/-- Distinct orders cannot cancel; this applies to genuine analytic functions. -/
theorem sum_order_distinct {f g : ℂ → ℂ} {z : ℂ}
    (h : analyticOrderAt f z ≠ analyticOrderAt g z) :
    analyticOrderAt (f + g) z = min (analyticOrderAt f z) (analyticOrderAt g z) :=
  analyticOrderAt_add_of_ne h

/-- Equal first-order terms of opposite sign permit every higher finite order. -/
theorem cancellation_arbitrary (n : ℕ) (hn : 1 < n) :
    analyticOrderAt (id : ℂ → ℂ) 0 = 1 ∧
    analyticOrderAt (fun z : ℂ => -z + z^n) 0 = 1 ∧
    analyticOrderAt (fun z : ℂ => z + (-z + z^n)) 0 = n := by
  have hp : analyticOrderAt (fun z : ℂ => z^n) 0 = n := by
    change analyticOrderAt ((id : ℂ → ℂ) ^ n) 0 = n
    simpa using (analyticOrderAt_pow (f := (id : ℂ → ℂ)) (z₀ := 0) (n := n) analyticAt_id)
  have hm : analyticOrderAt (-(id : ℂ → ℂ)) 0 = 1 := by simp
  have hlt : analyticOrderAt (-(id : ℂ → ℂ)) 0 <
      analyticOrderAt (fun z : ℂ => z^n) 0 := by
    rw [hm, hp]
    exact_mod_cast hn
  refine ⟨analyticOrderAt_id, ?_, ?_⟩
  · exact (analyticOrderAt_add_eq_left_of_lt hlt).trans hm
  · have he : (fun z : ℂ => z + (-z + z^n)) = (fun z : ℂ => z^n) := by
      funext z; ring
    rw [he, hp]

/-- Logarithmic derivative residue at any genuine zeta zero; no simplicity assumed. -/
theorem zeta_logDeriv_residue {z : ℂ} (hz : z ≠ 1) (hzero : riemannZeta z = 0) :
    ∃ n : ℕ, 0 < n ∧
      Tendsto (fun w => (w-z) * logDeriv riemannZeta w) (𝓝[≠] z) (𝓝 (n : ℂ)) := by
  obtain ⟨n, hn, g, hg, hgn, he⟩ := ATK.ComplexOrientedGermRepair.zeta_zero_factor hz hzero
  refine ⟨n, hn, ?_⟩
  have hgnear : ∀ᶠ w in 𝓝 z, g w ≠ 0 :=
    hg.continuousAt.eventually_ne hgn
  have hgan : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w := hg.eventually_analyticAt
  have hld : ContinuousAt (logDeriv g) z := hg.deriv.continuousAt.div hg.continuousAt hgn
  have hlim : Tendsto (fun w : ℂ => (n : ℂ) + (w-z) * logDeriv g w)
      (𝓝[≠] z) (𝓝 (n : ℂ)) := by
    have hsub : Tendsto (fun w : ℂ => w-z) (𝓝[≠] z) (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℂ => w-z) z := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.add (hsub.mul (hld.tendsto.mono_left nhdsWithin_le_nhds)) :
      Tendsto (fun w : ℂ => (n : ℂ) + (w-z) * logDeriv g w) (𝓝[≠] z)
        (𝓝 ((n : ℂ) + 0 * logDeriv g z)))
  refine hlim.congr' ?_
  filter_upwards [(logDeriv_congr_nhds he).filter_mono nhdsWithin_le_nhds,
    hgnear.filter_mono nhdsWithin_le_nhds, hgan.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hgnw hgw hne
  change w ≠ z at hne
  have hs : w - z ≠ 0 := sub_ne_zero.mpr hne
  rw [hw, logDeriv_fun_mul (f := fun x : ℂ => (x-z)^n) (g := g) w (pow_ne_zero n hs) hgnw (by fun_prop) hgw.differentiableAt]
  rw [logDeriv_fun_pow (f := fun x : ℂ => x-z) (by fun_prop)]
  have hbase : logDeriv (fun x : ℂ => x-z) w = 1/(w-z) := by
    rw [logDeriv_apply]
    simp
  rw [hbase]
  field_simp

/-- Normalize a coordinate by a chosen signed order. -/
noncomputable def normalize (p : ATK.ComplexOrientedGermRepair.Germ) (m : ℤ) :
    ATK.ComplexOrientedGermRepair.Germ := ⟨p.a, p.m - m, p.a_ne⟩

theorem normalized_coord (p : ATK.ComplexOrientedGermRepair.Germ) (m : ℤ)
    (hm : m ≤ p.m) :
    Tendsto (fun t => ATK.ComplexOrientedGermRepair.eval p t / (t : ℂ)^m)
      (𝓝[>] 0) (𝓝 (if p.m = m then p.a else 0)) := by
  let q := normalize p m
  have h : Tendsto (ATK.ComplexOrientedGermRepair.eval q) (𝓝[>] 0)
      (𝓝 (if p.m = m then p.a else 0)) := by
    split_ifs with he
    · exact ATK.ComplexOrientedGermRepair.finite_limit q (by simp [q, normalize, he])
    · exact ATK.ComplexOrientedGermRepair.zero_limit q (by
        change 0 < p.m - m
        omega)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [q, normalize, ATK.ComplexOrientedGermRepair.eval]
  rw [zpow_sub₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))), mul_div_assoc]

/-- Euclidean energy of a finite vector, normalized by any common lower order. -/
theorem vector_energy_limit {ι : Type*} (s : Finset ι)
    (p : ι → ATK.ComplexOrientedGermRepair.Germ) (m : ℤ)
    (hm : ∀ i ∈ s, m ≤ (p i).m) :
    Tendsto (fun t => ∑ i ∈ s, ‖ATK.ComplexOrientedGermRepair.eval (p i) t / (t : ℂ)^m‖^2)
      (𝓝[>] 0) (𝓝 (∑ i ∈ s, if (p i).m = m then ‖(p i).a‖^2 else 0)) := by
  apply tendsto_finsetSum
  intro i hi
  have h := ((normalized_coord (p i) m (hm i hi)).norm).pow 2
  by_cases he : (p i).m = m <;> simpa [he] using h

/-- Exact Euclidean length limit, not the sup norm of a Pi type. -/
theorem vector_length_limit {ι : Type*} (s : Finset ι)
    (p : ι → ATK.ComplexOrientedGermRepair.Germ) (m : ℤ)
    (hm : ∀ i ∈ s, m ≤ (p i).m) :
    Tendsto (fun t => Real.sqrt (∑ i ∈ s,
      ‖ATK.ComplexOrientedGermRepair.eval (p i) t / (t : ℂ)^m‖^2))
      (𝓝[>] 0) (𝓝 (Real.sqrt (∑ i ∈ s, if (p i).m = m then ‖(p i).a‖^2 else 0))) :=
  (Real.continuous_sqrt.continuousAt.tendsto).comp (vector_energy_limit s p m hm)

end ATK.GermCancellationRepair
#print axioms ATK.GermCancellationRepair.sum_order_distinct
#print axioms ATK.GermCancellationRepair.cancellation_arbitrary
#print axioms ATK.GermCancellationRepair.zeta_logDeriv_residue

#print axioms ATK.GermCancellationRepair.normalized_coord
#print axioms ATK.GermCancellationRepair.vector_energy_limit
#print axioms ATK.GermCancellationRepair.vector_length_limit
