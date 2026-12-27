import ATK.MordellWeilGeral
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

namespace ATK.BSDrankZeroTorsionRepair
open ATK.LigacaoBSD ATK.BSDInvariantes

/-- The actual cardinal-valued rank, not its potentially truncating toNat. -/
theorem rank_zero_iff_all_torsion (E : WeierstrassCurve ℚ) :
    postoMW E = 0 ↔
      ∀ P : E.toAffine.Point, P ∈ AddCommGroup.torsion E.toAffine.Point := by
  unfold postoMW
  rw [Cardinal.toENat_eq_zero, Module.rank_eq_zero_iff_isTorsion,
    ← isAddTorsion_iff_isTorsion_int]
  rfl

theorem zero_toNat_is_zero_or_top (E : WeierstrassCurve ℚ) :
    (postoMW E).toNat = 0 ↔ postoMW E = 0 ∨ postoMW E = ⊤ :=
  ENat.toNat_eq_zero

/-- Mordell–Weil excludes the infinite-rank case on the genuine elliptic domain. -/
theorem rank_toNat_zero_iff_all_torsion (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (postoMW E).toNat = 0 ↔
      ∀ P : E.toAffine.Point, P ∈ AddCommGroup.torsion E.toAffine.Point := by
  rw [zero_toNat_is_zero_or_top, rank_zero_iff_all_torsion]
  have hn := ATK.MordellWeilGeral.mordellWeil E (inferInstance : E.IsElliptic)
  simp [hn]

/-- The exact original consumer with its torsion premise filled by MW and
    the actual rank-zero assumption. No refined BSD or analytic rank assumed. -/
theorem regulator_of_rank_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h0 : (postoMW E).toNat = 0) : regulador E = 1 :=
  regulador_of_torsao h0 ((rank_toNat_zero_iff_all_torsion E).mp h0)

theorem regulator_of_true_rank_zero (E : WeierstrassCurve ℚ)
    (h0 : postoMW E = 0) : regulador E = 1 :=
  regulador_of_torsao (by rw [h0]; rfl) ((rank_zero_iff_all_torsion E).mp h0)

theorem curve32_regulator_replayed : regulador ATK.L4Base.E32 = 1 :=
  regulador_E32

end ATK.BSDrankZeroTorsionRepair
#print axioms ATK.BSDrankZeroTorsionRepair.rank_zero_iff_all_torsion
#print axioms ATK.BSDrankZeroTorsionRepair.zero_toNat_is_zero_or_top
#print axioms ATK.BSDrankZeroTorsionRepair.rank_toNat_zero_iff_all_torsion
#print axioms ATK.BSDrankZeroTorsionRepair.regulator_of_rank_zero
#print axioms ATK.BSDrankZeroTorsionRepair.regulator_of_true_rank_zero
#print axioms ATK.BSDrankZeroTorsionRepair.curve32_regulator_replayed
