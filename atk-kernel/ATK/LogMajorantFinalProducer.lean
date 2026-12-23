import ATK.FinalRoot

/-! Concrete port of historical LogMajorantFinalProducer, blob
b2fe89cbcae8d19858f92465d44cf29b00addd06.
The material bound is an explicit field, not an asserted inhabitant. -/
namespace ATK.LogMajorantFinalProducer
open ATK.Conditional.Riemann
open Filter Topology

noncomputable def logMajorant (K : ℝ) (N : ℕ) : ℝ :=
  K / Real.log ((N : ℝ) + 2)

structure Certificate where
  K : ℝ
  hK : 0 ≤ K
  dn_le : ∀ N : ℕ, DN N ≤ logMajorant K N

theorem uniformBound (h : Certificate) : UniformLogBound :=
  ⟨h.K, h.dn_le⟩

theorem convergence (h : Certificate) : Tendsto DN atTop (𝓝 0) :=
  DN_tendsto_zero (uniformBound h)

theorem riemann (h : Certificate) : RiemannHypothesis :=
  ATK.BaezDuarteBridge.baezDuarteCriterion (convergence h)

theorem noOffLineZero (h : Certificate) : IsEmpty ATK.ForaDaLinha.ZeroFora :=
  ATK.ForaDaLinha.riemann_iff_vazio.mp (riemann h)

end ATK.LogMajorantFinalProducer
#print axioms ATK.LogMajorantFinalProducer.uniformBound
#print axioms ATK.LogMajorantFinalProducer.convergence
#print axioms ATK.LogMajorantFinalProducer.riemann
#print axioms ATK.LogMajorantFinalProducer.noOffLineZero
