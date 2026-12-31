import ATK.WilsonSiteMarkovKernel20261231
import ATK.WilsonSUConditionalRectangle20261231

/-! Exact locality of the native Wilson conditional probability.  The
normalization cancels the entire exterior action, including plaquettes
that do not meet the updated site.  This applies also to degenerate
periodic lattices where the three vertices can coincide. -/
open MeasureTheory
open scoped ENNReal
namespace ATK.BaseRedeCalibre
open ATK.BaseWilsonMedida
variable {d L : ℕ} [NeZero L] {G : Type*}
 [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- The three vertices that source the four directed links of a plaquette. -/
def plaquetteSources (x : Sitio d L) (i j : Fin d) : Set (Sitio d L) :=
  {y | y=x ∨ y=x+e i ∨ y=x+e j}

def siteNeighborhood (s : Sitio d L) : Set (Sitio d L) :=
  {y | ∃ x : Sitio d L, ∃ i j : Fin d,
    s ∈ plaquetteSources x i j ∧ y ∈ plaquetteSources x i j}

theorem plaquette_update_eq_of_outside (U : Elos d L G)
    (s x : Sitio d L) (i j : Fin d) (g : Fin d → G)
    (hs : s ∉ plaquetteSources x i j) :
    plaqueta (siteUpdate U s g) x i j = plaqueta U x i j := by
  have h₀ : x ≠ s := fun h => hs (Or.inl h.symm)
  have h₁ : x+e i ≠ s := fun h => hs (Or.inr (Or.inl h.symm))
  have h₂ : x+e j ≠ s := fun h => hs (Or.inr (Or.inr h.symm))
  simp [plaqueta, siteUpdate, h₀,h₁,h₂]

theorem plaquette_update_local_eq (U V : Elos d L G)
    (s x : Sitio d L) (i j : Fin d) (g : Fin d → G)
    (hs : s ∈ plaquetteSources x i j)
    (hUV : ∀ y ∈ siteNeighborhood s, y ≠ s → ∀ k, U y k = V y k) :
    plaqueta (siteUpdate U s g) x i j =
       plaqueta (siteUpdate V s g) x i j := by
  have hl (y : Sitio d L) (hy : y ∈ plaquetteSources x i j) (k : Fin d) :
      siteUpdate U s g y k = siteUpdate V s g y k := by
    by_cases h : y=s
    · simp [siteUpdate, h]
    · simp only [siteUpdate, if_neg h]
      exact hUV y ⟨x,i,j,hs,hy⟩ h k
  unfold plaqueta
  rw [hl x (Or.inl rfl), hl (x+e i) (Or.inr (Or.inl rfl)),
    hl (x+e j) (Or.inr (Or.inr rfl)), hl x (Or.inl rfl)]

theorem wilson_local_action_contrast (χ : G → ℝ) (U V : Elos d L G)
    (s : Sitio d L) (g h : Fin d → G)
    (hUV : ∀ y ∈ siteNeighborhood s, y ≠ s → ∀ k, U y k = V y k) :
    wilson χ (siteUpdate U s g) - wilson χ (siteUpdate U s h) =
    wilson χ (siteUpdate V s g) - wilson χ (siteUpdate V s h) := by
  classical
  unfold wilson
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hs : s∈plaquetteSources x i j
  · rw [plaquette_update_local_eq U V s x i j g hs hUV,
        plaquette_update_local_eq U V s x i j h hs hUV]
  · rw [plaquette_update_eq_of_outside U s x i j g hs,
        plaquette_update_eq_of_outside U s x i j h hs,
        plaquette_update_eq_of_outside V s x i j g hs,
        plaquette_update_eq_of_outside V s x i j h hs]
    simp

/-- All exterior energy cancels exactly, so no dependence on the volume
or on remote configurations is hidden in the normalized density. -/
theorem wilson_siteDensity_locality (χ : G → ℝ)
    (U V : Elos d L G) (s : Sitio d L) (β : ℝ)
    (μ : Measure (Fin d → G))
    (hUV : ∀ y ∈ siteNeighborhood s, y ≠ s → ∀ k, U y k = V y k) :
    siteDensity χ U s β μ = siteDensity χ V s β μ := by
  let h : Fin d → G := fun _ => 1
  let c := Real.exp (-β*(wilson χ (siteUpdate U s h)-wilson χ (siteUpdate V s h)))
  have hc : 0 < c := Real.exp_pos _
  have hw (g : Fin d → G) : siteWeight χ U s β g = c * siteWeight χ V s β g := by
    have hcon := wilson_local_action_contrast χ U V s g h hUV
    unfold siteWeight c
    rw [← Real.exp_add]
    congr 1
    linarith [congrArg (fun z : ℝ => β*z) hcon]
  have hz : sitePartition χ U s β μ = c * sitePartition χ V s β μ := by
    unfold sitePartition
    simp_rw [hw]
    rw [integral_const_mul]
  funext g
  unfold siteDensity
  rw [hw,hz]
  exact mul_div_mul_left _ _ hc.ne'

theorem wilson_siteLaw_locality (χ : G → ℝ)
    (U V : Elos d L G) (s : Sitio d L) (β : ℝ)
    (μ : Measure (Fin d → G))
    (hUV : ∀ y ∈ siteNeighborhood s, y ≠ s → ∀ k, U y k = V y k) :
    siteLaw χ U s β μ = siteLaw χ V s β μ := by
  unfold siteLaw
  rw [wilson_siteDensity_locality χ U V s β μ hUV]

#print axioms plaquette_update_eq_of_outside
#print axioms plaquette_update_local_eq
#print axioms wilson_local_action_contrast
#print axioms wilson_siteDensity_locality
#print axioms wilson_siteLaw_locality
end ATK.BaseRedeCalibre
