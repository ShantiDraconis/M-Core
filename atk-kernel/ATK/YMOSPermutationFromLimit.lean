import ATK.YMOsterwalderSchrader

/-! A genuine OS3 producer for the existing Wilson continuum target.
No existence of a continuum limit or positive gap is asserted. -/
open scoped BigOperators
open MeasureTheory Filter Topology
namespace ATK.YMOS
set_option maxHeartbeats 1600000

theorem correlacao_perm {N L n : ℕ} {G : Subgroup (UN N)} (μ : Measure G)
    (β : ℝ) (σ : Equiv.Perm (Fin n)) (x : Fin n → Sitio L) :
    correlacao μ L β (x ∘ σ) = correlacao μ L β x := by
  unfold correlacao
  have heq : (fun U : Calibre G L => ∏ i, densidade U ((x ∘ σ) i)) =
      (fun U : Calibre G L => ∏ i, densidade U (x i)) := by
    funext U
    exact Equiv.prod_comp σ (fun i => densidade U (x i))
  rw [heq]

theorem schwingerRede_perm {N L n : ℕ} {G : Subgroup (UN N)} (μ : Measure G)
    (a β Z : ℝ) (f g : Teste n) (σ : Equiv.Perm (Fin n))
    (h : ∀ x, g x = f (x ∘ σ)) :
    schwingerRede μ L a β Z n g = schwingerRede μ L a β Z n f := by
  unfold schwingerRede
  apply congrArg (fun z : ℝ => a ^ (4*n) * Z ^ n * z)
  let e : (Fin n → Sitio L) ≃ (Fin n → Sitio L) :=
    { toFun := fun x => x ∘ σ
      invFun := fun x => x ∘ σ.symm
      left_inv := by intro x; funext i; simp [Function.comp_def]
      right_inv := by intro x; funext i; simp [Function.comp_def] }
  apply Fintype.sum_equiv e
  intro x
  change correlacao μ L β x * g (fun i => posicao a (x i)) =
    correlacao μ L β (x ∘ σ) * f (fun i => posicao a ((x ∘ σ) i))
  rw [correlacao_perm μ β σ x, h]
  rfl

/-- OS3 follows automatically from the exact Wilson continuum limit. -/
theorem OS3_of_limiteContinuo {N : ℕ} {G : Subgroup (UN N)} (μ : Measure G)
    {W : Schwinger} (hL : LimiteContinuo μ W) : OS3 W := by
  intro n f g σ h
  obtain ⟨a, β, Z, L, _, _, _, hlim⟩ := hL
  have same : (fun j => schwingerRede μ (L j) (a j) (β j) (Z j) n g) =
      (fun j => schwingerRede μ (L j) (a j) (β j) (Z j) n f) := by
    funext j
    exact schwingerRede_perm μ (a j) (β j) (Z j) f g σ h
  have hg := hlim n g
  rw [same] at hg
  exact tendsto_nhds_unique hg (hlim n f)

/-- Exact target with only the independently required conditions on the same W. -/
def YM_OS_SemOS3 : Prop :=
  ∀ (N : ℕ) (G : Subgroup (UN N)), CompactoSimples G →
    ∀ μ : Measure G, IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
      ∃ W : Schwinger, LimiteContinuo μ W ∧ OS1 W ∧ OS2 W ∧ NaoGaussiana W ∧
        ∃ Δ : ℝ, 0 < Δ ∧ GapEuclidiano W Δ

theorem ym_os_iff_semOS3 : YM_OS ↔ YM_OS_SemOS3 := by
  constructor
  · intro h N G hG μ hm hi
    obtain ⟨W, hL, h1, h2, _, hng, hgap⟩ := h N G hG μ hm hi
    exact ⟨W, hL, h1, h2, hng, hgap⟩
  · intro h N G hG μ hm hi
    obtain ⟨W, hL, h1, h2, hng, hgap⟩ := h N G hG μ hm hi
    exact ⟨W, hL, h1, h2, OS3_of_limiteContinuo μ hL, hng, hgap⟩

end ATK.YMOS
#print axioms ATK.YMOS.correlacao_perm
#print axioms ATK.YMOS.schwingerRede_perm
#print axioms ATK.YMOS.OS3_of_limiteContinuo
#print axioms ATK.YMOS.ym_os_iff_semOS3
