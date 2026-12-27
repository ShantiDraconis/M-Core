import ATK.N6CenteredCopies

open Complex Filter Topology Metric
namespace ATK.N6CenteredProduct

variable {ι : Type*}

/-- Transport the established locally uniform genus-one product limit to the
affine central coordinate, with the original affine exponential included. -/
theorem transport_canonical
    (P : ι → C(ℂ, ℂ)) (F : C(ℂ, ℂ)) (l : Filter ι)
    (h : ∀ R : ℝ, 0 < R → TendstoUniformlyOn (fun n z => P n z) F l (closedBall 0 R))
    (S : ℕ → ι) (hS : Tendsto S atTop l) (c d A B : ℂ) :
    Tendsto
      (fun n => (⟨fun z => cexp (A+B*(c+d*z)) * P (S n) (c+d*z),
        by fun_prop⟩ : C(ℂ, ℂ))) atTop
      (𝓝 (⟨fun z => cexp (A+B*(c+d*z)) * F (c+d*z),
        by fun_prop⟩ : C(ℂ, ℂ))) := by
  let g : ℂ → ℂ := fun z => c+d*z
  let V : ℕ → C(ℂ, ℂ) := fun n => ⟨fun z => P (S n) (g z), by
    exact (P (S n)).continuous.comp (by dsimp [g]; fun_prop)⟩
  let W : C(ℂ, ℂ) := ⟨fun z => F (g z), F.continuous.comp (by dsimp [g]; fun_prop)⟩
  let E : C(ℂ, ℂ) := ⟨fun z => cexp (A+B*(c+d*z)), by fun_prop⟩
  have hVW : Tendsto V atTop (𝓝 W) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    have hI : IsCompact (g '' K) := hK.image (by dsimp [g]; fun_prop)
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hI.isBounded
    let R' := max R 1
    have hp : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hinside : K ⊆ g ⁻¹' closedBall 0 R' := by
      intro z hz
      change g z ∈ closedBall (0 : ℂ) R'
      have him : g z ∈ g '' K := Set.mem_image_of_mem g hz
      have hm : g z ∈ closedBall (0 : ℂ) R := hR him
      exact closedBall_subset_closedBall (le_max_left R 1) hm
    have hu := ((h R' hp).comp g).mono hinside
    change TendstoUniformlyOn (fun n z => P (S n) (g z)) (fun z => F (g z)) atTop K
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    exact hS.eventually (hu ε hε)
  change Tendsto (fun n => E * V n) atTop (𝓝 (E*W))
  exact tendsto_const_nhds.mul hVW

end ATK.N6CenteredProduct
#print axioms ATK.N6CenteredProduct.transport_canonical
