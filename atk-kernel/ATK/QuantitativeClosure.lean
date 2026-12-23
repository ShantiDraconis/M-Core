import ATK.LogMajorantFinalProducer
import ATK.RiemannConcrete
import ATK.ForaDaLinha

namespace ATK.QuantitativeClosure
open ATK.Conditional.Riemann Filter Topology

noncomputable def energy (N : ℕ) : ℝ :=
  DN N * Real.log ((N : ℝ) + 2)

theorem log_pos (N : ℕ) : 0 < Real.log ((N : ℝ) + 2) := by
  apply Real.log_pos
  have h : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

theorem energy_nonneg (N : ℕ) : 0 ≤ energy N :=
  mul_nonneg (DN_nonneg N) (log_pos N).le

theorem energy_le_log (N : ℕ) : energy N ≤ Real.log ((N : ℝ) + 2) := by
  unfold energy
  simpa using mul_le_mul_of_nonneg_right (ATK.RiemannConcrete.DN_le_one N) (log_pos N).le

theorem bound_iff (K : ℝ) (N : ℕ) :
    DN N ≤ ATK.LogMajorantFinalProducer.logMajorant K N ↔ energy N ≤ K := by
  unfold ATK.LogMajorantFinalProducer.logMajorant energy
  exact le_div_iff₀ (log_pos N)

structure Parameter where
  K : ℝ
  dn_le : ∀ N, energy N ≤ K

theorem parameter_nonneg (p : Parameter) : 0 ≤ p.K :=
  (energy_nonneg 0).trans (p.dn_le 0)

def certificate (p : Parameter) : ATK.LogMajorantFinalProducer.Certificate :=
  ⟨p.K, parameter_nonneg p, fun N => (bound_iff p.K N).mpr (p.dn_le N)⟩

theorem inhabited_iff : Nonempty Parameter ↔ UniformLogBound := by
  constructor
  · rintro ⟨p⟩
    exact ATK.LogMajorantFinalProducer.uniformBound (certificate p)
  · rintro ⟨K, hK⟩
    exact ⟨⟨K, fun N => (bound_iff K N).mp (hK N)⟩⟩

theorem convergence (p : Parameter) : Tendsto DN atTop (𝓝 0) :=
  ATK.LogMajorantFinalProducer.convergence (certificate p)

theorem terminal (p : Parameter) : IsEmpty ATK.ForaDaLinha.ZeroFora :=
  ATK.LogMajorantFinalProducer.noOffLineZero (certificate p)

theorem obstruction (z : ATK.ForaDaLinha.ZeroFora) : ¬ Nonempty Parameter := by
  rintro ⟨p⟩
  exact (terminal p).false z

end ATK.QuantitativeClosure
#print axioms ATK.QuantitativeClosure.energy_nonneg
#print axioms ATK.QuantitativeClosure.energy_le_log
#print axioms ATK.QuantitativeClosure.bound_iff
#print axioms ATK.QuantitativeClosure.inhabited_iff
#print axioms ATK.QuantitativeClosure.terminal
#print axioms ATK.QuantitativeClosure.obstruction
