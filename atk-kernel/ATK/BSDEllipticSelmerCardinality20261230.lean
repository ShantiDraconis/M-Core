import ATK.BSDEllipticUniversalKummer20261230
import ATK.BSDMordellWeilQuotientCardinality20261230
open Field Classical
namespace ATK.BSDEllipticSelmerCardinality
open ATK.BSDRefinada ATK.BSDEllipticKummerExact ATK.BSDEllipticSelmerQuotient
open ATK.BSDEllipticUniversalKummer ATK.BSDEllipticKummerGeometry
open ATK.BSDMordellWeilQuotientCardinality ATK.FiniteTorsionLayers

/-- Exactness at Selmer: the kernel of the original map to Sha[n] is
precisely the image of the rational Kummer injection. -/
theorem kummer_image_eq_selmer_kernel (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    (universalKummerInjection E n hn).range = (selmerToSha E n).ker := by
  ext s
  constructor
  · rintro ⟨P,hP⟩
    subst s
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective _ P
    change selmerToSha E n (kummerHom E n (pontosBar_n_divisible E n hn) P) = 0
    apply Subtype.ext
    apply Subtype.ext
    let Q := Classical.choose (pontosBar_n_divisible E n hn (rationalInclusion E P))
    change QuotientAddGroup.mk' (cobordos E) (delta E Q) = 0
    exact (QuotientAddGroup.eq_zero_iff (N:=cobordos E) _).mpr (delta_mem_cobordos E Q)
  · intro hs
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective _ s
    have hz : QuotientAddGroup.mk' (cobordos E) g.val = 0 := by
      change selmerToSha E n (QuotientAddGroup.mk' _ g) = 0 at hs
      exact congrArg (fun a : layer (sha E) n => a.val.val) hs
    obtain ⟨Q,hQ⟩ := (QuotientAddGroup.eq_zero_iff (N:=cobordos E) g.val).mp hz
    have hG : g.val = delta E Q := by
      apply Subtype.ext
      funext σ
      rw [hQ,delta_apply]
    have hfix : ∀ σ : absoluteGaloisGroup ℚ, acao E σ (n • Q) = n • Q := by
      intro σ
      have hg : n • g.val = 0 := g.property.2
      rw [hG] at hg
      have hv := congrArg (fun f : cociclos E => (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ) hg
      change n • (delta E Q : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0 at hv
      rw [delta_apply,nsmul_sub,←map_nsmul] at hv
      exact sub_eq_zero.mp hv
    obtain ⟨P,hP⟩ := fixed_geometric_points_are_rational E (n • Q) hfix
    change rationalInclusion E P = n • Q at hP
    refine ⟨QuotientAddGroup.mk' _ P,?_⟩
    change kummerHom E n (pontosBar_n_divisible E n hn) P = QuotientAddGroup.mk' _ g
    change kummerClass E n P (Classical.choose (pontosBar_n_divisible E n hn (rationalInclusion E P)))
      (Classical.choose_spec (pontosBar_n_divisible E n hn (rationalInclusion E P))) = _
    rw [kummerClass_choice E n P _ Q _ hP.symm]
    unfold kummerClass
    congr 1
    apply Subtype.ext
    exact hG.symm

/-- Exact middle-cardinality identity. Finiteness of the arithmetic Selmer
group is explicit; it is not inferred from geometric torsion. -/
theorem selmer_cardinality_product (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) [Finite (EllipticSelmer E n)] :
    Nat.card (EllipticSelmer E n) =
      Nat.card (RationalPoint E ⧸ (nsmulAddMonoidHom (α:=RationalPoint E) n).range) *
      Nat.card (layer (sha E) n) := by
  let i := universalKummerInjection E n hn
  let f := selmerToSha E n
  have hi : Function.Injective i := universalKummerInjection_injective E n hn
  have hf : Function.Surjective f := selmer_to_sha_surjective E n hn
  have hker : i.range = f.ker := kummer_image_eq_selmer_kernel E n hn
  have hiCard : Nat.card i.range =
      Nat.card (RationalPoint E ⧸ (nsmulAddMonoidHom (α:=RationalPoint E) n).range) :=
    Nat.card_congr (Equiv.ofInjective i hi).symm
  have hfCard : Nat.card f.range = Nat.card (layer (sha E) n) := by
    rw [AddMonoidHom.range_eq_top.mpr hf,AddSubgroup.card_top]
  calc
    _ = Nat.card f.ker * Nat.card f.range := (AddSubgroup.card_ker_mul_card_range f).symm
    _ = _ := by rw [←hker,hiCard,hfCard]

#print axioms kummer_image_eq_selmer_kernel
#print axioms selmer_cardinality_product
end ATK.BSDEllipticSelmerCardinality
