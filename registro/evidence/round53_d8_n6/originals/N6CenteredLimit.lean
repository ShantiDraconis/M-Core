import ATK.N6CenteredShift
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UniformSpace.CompactConvergence

open Filter Topology Complex
namespace ATK.N6CenteredProduct

noncomputable def multiplier (u : ℂ × ℂ) : C(ℂ, ℂ) :=
  ⟨fun z => u.1 * cexp (u.2 * z), by fun_prop⟩

theorem multiplier_continuous : Continuous multiplier := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : (ℂ × ℂ) × ℂ => x.1.1 * cexp (x.1.2 * x.2))
  fun_prop

/-- Uniform convergence on every compact set follows from the compact-open
topology. Parity cancels the entire limiting linear exponential. The
approximants need not have real zeros, only the separate strip constraint. -/
theorem compact_even_limit
    (P Q : ℕ → C(ℂ, ℂ)) (F : C(ℂ, ℂ))
    (a b : ℕ → ℂ) (a₀ b₀ : ℂ)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (ha₀ : a₀ ≠ 0) (hF₀ : F 0 ≠ 0)
    (hP : Tendsto P atTop (𝓝 F))
    (hrep : ∀ n z, Q n z = P n z * (a n * cexp (b n * z)))
    (hQeven : ∀ n z, Q n (-z) = Q n z)
    (hFeven : ∀ z, F (-z) = F z) :
    b₀ = 0 ∧ ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n z => Q n z) (fun z => a₀ * F z) atTop K := by
  have hm : Tendsto (fun n => multiplier (a n, b n)) atTop (𝓝 (multiplier (a₀,b₀))) :=
    (multiplier_continuous.continuousAt.tendsto).comp (ha.prodMk_nhds hb)
  let G : C(ℂ, ℂ) := F * multiplier (a₀,b₀)
  have hG : Tendsto Q atTop (𝓝 G) := by
    apply (hP.mul hm).congr
    intro n
    apply ContinuousMap.ext
    intro z
    exact (hrep n z).symm
  have hpw (z : ℂ) : Tendsto (fun n => Q n z) atTop (𝓝 (G z)) :=
    ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hG) {z}
      isCompact_singleton).tendsto_at (Set.mem_singleton z)
  have heG (z : ℂ) : G (-z) = G z :=
    tendsto_nhds_unique (hpw (-z)) ((hpw z).congr fun n => (hQeven n z).symm)
  have hG0 : G 0 ≠ 0 := by
    change F 0 * (a₀ * cexp (b₀ * 0)) ≠ 0
    simpa using mul_ne_zero hF₀ ha₀
  have hzero : b₀ = 0 :=
    even_exponential_coefficient_zero G (fun z => a₀ * F z) b₀ (G.continuousAt 0)
      hG0 heG (fun z => by simp only [hFeven]) (fun z => by
        change F z * (a₀ * cexp (b₀*z)) = _
        ring)
  refine ⟨hzero, fun K hK => ?_⟩
  apply ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hG) K hK).congr_right
  intro z hz
  change F z * (a₀ * cexp (b₀*z)) = a₀ * F z
  rw [hzero, zero_mul, Complex.exp_zero, mul_one, mul_comm]

end ATK.N6CenteredProduct
#print axioms ATK.N6CenteredProduct.multiplier_continuous
#print axioms ATK.N6CenteredProduct.compact_even_limit
