import ATK.BSDrankZeroTorsionRepair

namespace ATK.BSDPositiveRankPoint42
open ATK.LigacaoBSD ATK.BSDrankZeroTorsionRepair

/-- An actual rational point with infinite order characterizes positive MW rank. -/
theorem rank_positive_iff_point_infinite (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    0 < (postoMW E).toNat ↔
      ∃ P : E.toAffine.Point, ∀ n : ℕ, 0 < n → n • P ≠ 0 := by
  have h := rank_toNat_zero_iff_all_torsion E
  rw [Nat.pos_iff_ne_zero, ne_eq, h]
  push Not
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨P, ?_⟩
    intro n hn hz
    exact hP (AddCommGroup.mem_torsion P |>.mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hz⟩))
  · rintro ⟨P,hP⟩
    refine ⟨P, ?_⟩
    intro hm
    obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((AddCommGroup.mem_torsion P).mp hm)
    exact hP n hn hz

/-- Faithful replacement for the historical WeakBSD_rational_points theorem:
    only rank equality at the given curve and positive analytic order are needed. -/
theorem point_of_rank_equality (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hrank : analyticOrderAt L 1 = postoMW E)
    (horder : 1 ≤ analyticOrderAt L 1) :
    ∃ P : E.toAffine.Point, ∀ n : ℕ, 0 < n → n • P ≠ 0 := by
  apply (rank_positive_iff_point_infinite E).mp
  have hne : postoMW E ≠ 0 := by
    rw [hrank] at horder
    intro h
    rw [h] at horder
    norm_num at horder
  have htop := ATK.MordellWeilGeral.mordellWeil E (inferInstance : E.IsElliptic)
  exact Nat.pos_of_ne_zero (fun hz => (ENat.toNat_eq_zero.mp hz).elim hne htop)

/-- In particular the original fixed-model ClayBSD hypothesis, plus a positive
    analytic order of the actual continuation, yields a non-torsion point. -/
theorem point_of_clayBSD (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (F : ℂ → ℂ) (hF : Continuacao E F) (horder : 1 ≤ analyticOrderAt F 1)
    (hBSD : ClayBSD) :
    ∃ P : E.toAffine.Point, ∀ n : ℕ, 0 < n → n • P ≠ 0 := by
  obtain ⟨L,hL,hrank⟩ := hBSD E (inferInstance : E.IsElliptic)
  have he : L = F := continuacao_unica hL hF
  rw [he] at hrank
  exact point_of_rank_equality E F hrank horder

end ATK.BSDPositiveRankPoint42

#print axioms ATK.BSDPositiveRankPoint42.rank_positive_iff_point_infinite
#print axioms ATK.BSDPositiveRankPoint42.point_of_rank_equality
#print axioms ATK.BSDPositiveRankPoint42.point_of_clayBSD
