import ATK.WilsonLocalPerturbation20261231
import ATK.SpecialUnitaryWilsonProducer

namespace ATK.SpecialUnitaryWilsonProducer
open ATK.BaseRedeCalibre
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]

/-- Exact actual SU(N) Wilson Boltzmann perturbation estimate. No measure
or normalization assumptions. In d=4 its exponent is 96 |β| card N,
independent of the periodic lattice length. -/
theorem actual_su_local_boltzmann_ratio (U V : Elos d L (SU N))
    (s : Sitio d L) (β : ℝ)
    (h : ∀ y ≠ s, ∀ j, U y j = V y j) :
    Real.exp (-(|β| * (6*(Fintype.card N : ℝ)*(d:ℝ)^2))) ≤
      Real.exp (-β*wilson suTrace U)/Real.exp (-β*wilson suTrace V) ∧
    Real.exp (-β*wilson suTrace U)/Real.exp (-β*wilson suTrace V) ≤
      Real.exp (|β| * (6*(Fintype.card N : ℝ)*(d:ℝ)^2)) :=
  local_Wilson_boltzmann_ratio suTrace (Fintype.card N) (by positivity)
    suTrace_abs U V s h β

#print axioms actual_su_local_boltzmann_ratio
end ATK.SpecialUnitaryWilsonProducer
