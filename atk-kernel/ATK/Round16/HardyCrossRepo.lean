import ATK.ZeroClasses.HardyTeorema

/-! Exact source slice: ClayRiemannProof.Zeta.Symmetry.Z from
7b3fb78d6a680172934c37a48e94cf971ee4283d (blob 5cbd1e2f...);
Hardy1914 and Z_nonempty_de_hardy from EixoRiemann/Mapa.lean
(blob d38f110dd...). Namespace, propositions and original proof body preserved.
The remainder of the external module is not replayed by this slice. -/
open Complex Set

namespace ClayRiemannProof.Zeta.Symmetry
def Z : Set ℂ := {s | riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}
end ClayRiemannProof.Zeta.Symmetry

open ClayRiemannProof.Zeta.Symmetry

namespace EixoRiemann
def Hardy1914 : Prop := {s : ℂ | s ∈ Z ∧ s.re = 1 / 2}.Infinite

theorem Z_nonempty_de_hardy (h : Hardy1914) : Z.Nonempty := by
  obtain ⟨s, hs⟩ := h.nonempty
  exact ⟨s, hs.1⟩
end EixoRiemann

namespace ATK.Round16
/-- Transfer the exact Hardy proof from positive real heights to complex critical zeros. -/
theorem row979_exact : EixoRiemann.Hardy1914 := by
  let f : ℝ → ℂ := fun t => 1 / 2 + (t : ℂ) * I
  have hinj : Function.Injective f := by
    intro x y h
    have him := congrArg Complex.im h
    simpa [f] using him
  have hinf : ATK.AtaqueRH.zerosReta.Infinite := ATK.ZeroClasses.Hardy.hardy
  have hfi : (f '' ATK.AtaqueRH.zerosReta).Infinite := hinf.image hinj.injOn
  apply hfi.mono
  rintro s ⟨t, ht, rfl⟩
  have hz : riemannZeta (f t) = 0 := ht.2
  have hre : (f t).re = 1 / 2 := by simp [f]
  exact ⟨⟨hz, by rw [hre]; norm_num, by rw [hre]; norm_num⟩, hre⟩

theorem row979_consumer : Z.Nonempty :=
  EixoRiemann.Z_nonempty_de_hardy row979_exact

#print axioms row979_exact
#print axioms row979_consumer
end ATK.Round16
