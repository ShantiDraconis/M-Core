import BSDMeromorphicTransport61
import ATK.LigacaoBSD

namespace BSDMeromorphicTransport61
open WeierstrassCurve
-- Comparator statement (exact shape recovered from external pin).
def ExternalWeakBSD : Prop :=
  ∀ E : WeierstrassCurve.Affine ℚ, E.IsElliptic →
    ∃ L : ℂ → ℂ,
      (Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s) ∧
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

theorem weakBSD_transport_ClayBSD (hExt : ExternalWeakBSD)
    (hMod : ATK.LigacaoBSD.Modularidade) (hMW : ATK.LigacaoBSD.MordellWeil) :
    ATK.LigacaoBSD.ClayBSD := by
  intro E hE
  obtain ⟨G,hG,hord⟩ := hMod E hE
  obtain ⟨L,⟨hL,hLa⟩,hLo⟩ := hExt E.toAffine hE
  have hA : ∀ s : ℂ, 3/2 < s.re → L s = G s := by
    intro s hs
    exact (hLa s hs).trans (hG.2 s hs).symm
  have hOrder := analytic_order_transport L G (Module.finrank ℤ E.toAffine.Point) hL hG.1 hA hLo
  refine ⟨G,hG,?_⟩
  rw [hOrder]
  exact (rank_conversion (hMW E hE)).symm

theorem weakBSD_transport_RankOpen (refinada : ATK.LigacaoBSD.CurvaQ → Prop) (hExt : ExternalWeakBSD)
    (hMod : ATK.LigacaoBSD.Modularidade) (hMW : ATK.LigacaoBSD.MordellWeil) :
    ATK.Conditional.BSD.RankOpen (ATK.LigacaoBSD.modeloPosto refinada) := by
  have hRank : ATK.Conditional.BSD.BSDRank (ATK.LigacaoBSD.modeloPosto refinada) :=
    (ATK.LigacaoBSD.posto_iff hMod hMW _).mpr
      (weakBSD_transport_ClayBSD hExt hMod hMW)
  intro E _
  exact (hRank E).symm

theorem weakBSD_transport_GrossZagierKolyvagin (refinada : ATK.LigacaoBSD.CurvaQ → Prop) (hExt : ExternalWeakBSD)
    (hMod : ATK.LigacaoBSD.Modularidade) (hMW : ATK.LigacaoBSD.MordellWeil) :
    ATK.Conditional.BSD.GrossZagierKolyvagin (ATK.LigacaoBSD.modeloPosto refinada) := by
  have hRank : ATK.Conditional.BSD.BSDRank (ATK.LigacaoBSD.modeloPosto refinada) :=
    (ATK.LigacaoBSD.posto_iff hMod hMW _).mpr
      (weakBSD_transport_ClayBSD hExt hMod hMW)
  intro E _
  exact (hRank E).symm

-- Strength already visible in the original WeakBSD proof body: hL.1 is
-- differentiability and hrank supplies the natural analytic order AND cardinal rank.
def ExternalEntireWeakBSD : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a:ℕ∞) ∧
        Module.rank ℤ E.toAffine.Point = (a:Cardinal)

theorem entire_weakBSD_to_modularity (hExt : ExternalEntireWeakBSD) :
    ATK.LigacaoBSD.Modularidade := by
  intro E hE
  obtain ⟨L,hD,hL,a,ha,hr⟩ := hExt E hE
  exact ⟨L,⟨hD,hL⟩,by rw [ha]; simp⟩

theorem entire_weakBSD_to_mordellWeil (hExt : ExternalEntireWeakBSD) :
    ATK.LigacaoBSD.MordellWeil := by
  intro E hE
  obtain ⟨L,hD,hL,a,ha,hr⟩ := hExt E hE
  unfold ATK.LigacaoBSD.postoMW
  rw [hr]
  simp

theorem entire_weakBSD_to_ClayBSD (hExt : ExternalEntireWeakBSD) :
    ATK.LigacaoBSD.ClayBSD := by
  intro E hE
  obtain ⟨L,hD,hL,a,ha,hr⟩ := hExt E hE
  refine ⟨L,⟨hD,hL⟩,?_⟩
  unfold ATK.LigacaoBSD.postoMW
  rw [hr,ha]
  simp

theorem entire_weakBSD_to_RankOpen (refinada : ATK.LigacaoBSD.CurvaQ → Prop)
    (hExt : ExternalEntireWeakBSD) :
    ATK.Conditional.BSD.RankOpen (ATK.LigacaoBSD.modeloPosto refinada) := by
  have hRank := (ATK.LigacaoBSD.posto_iff
    (entire_weakBSD_to_modularity hExt) (entire_weakBSD_to_mordellWeil hExt) refinada).mpr
    (entire_weakBSD_to_ClayBSD hExt)
  intro E _
  exact (hRank E).symm

theorem entire_weakBSD_to_GrossZagierKolyvagin (refinada : ATK.LigacaoBSD.CurvaQ → Prop)
    (hExt : ExternalEntireWeakBSD) :
    ATK.Conditional.BSD.GrossZagierKolyvagin (ATK.LigacaoBSD.modeloPosto refinada) := by
  have hRank := (ATK.LigacaoBSD.posto_iff
    (entire_weakBSD_to_modularity hExt) (entire_weakBSD_to_mordellWeil hExt) refinada).mpr
    (entire_weakBSD_to_ClayBSD hExt)
  intro E _
  exact (hRank E).symm

#print axioms entire_weakBSD_to_modularity
#print axioms entire_weakBSD_to_mordellWeil
#print axioms entire_weakBSD_to_ClayBSD
#print axioms entire_weakBSD_to_RankOpen
#print axioms entire_weakBSD_to_GrossZagierKolyvagin
#print axioms weakBSD_transport_ClayBSD
#print axioms weakBSD_transport_RankOpen
#print axioms weakBSD_transport_GrossZagierKolyvagin
end BSDMeromorphicTransport61
