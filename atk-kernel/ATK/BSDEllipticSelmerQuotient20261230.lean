import ATK.BSDEllipticKummerRational20261230
import ATK.BSDEllipticTwoDivisible20261230
import ATK.FiniteTorsionLayers
open Field Classical
namespace ATK.BSDEllipticSelmerQuotient
open ATK.BSDRefinada ATK.BSDEllipticCoboundaryContinuity
open ATK.BSDEllipticSelmerLocalLift ATK.BSDEllipticTwoDivisible
open ATK.FiniteTorsionLayers

/-- The actual continuous coboundary homomorphism on geometric points. -/
noncomputable def delta (E : WeierstrassCurve ℚ) :
    PontosBar E ℚ →+ cociclos E where
  toFun Q := Classical.choose (continuous_coboundary E Q)
  map_zero' := by
    apply Subtype.ext
    funext σ
    change ((Classical.choose (continuous_coboundary E 0) : cociclos E) :
      absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0
    rw [Classical.choose_spec (continuous_coboundary E 0) σ,map_zero,sub_zero]
  map_add' P Q := by
    apply Subtype.ext
    funext σ
    change ((Classical.choose (continuous_coboundary E (P+Q)) : cociclos E) :
      absoluteGaloisGroup ℚ → PontosBar E ℚ) σ =
      ((Classical.choose (continuous_coboundary E P) : cociclos E) :
        absoluteGaloisGroup ℚ → PontosBar E ℚ) σ +
      ((Classical.choose (continuous_coboundary E Q) : cociclos E) :
        absoluteGaloisGroup ℚ → PontosBar E ℚ) σ
    rw [Classical.choose_spec (continuous_coboundary E (P+Q)) σ,
      Classical.choose_spec (continuous_coboundary E P) σ,
      Classical.choose_spec (continuous_coboundary E Q) σ,map_add]
    abel

theorem delta_apply (E : WeierstrassCurve ℚ) (Q : PontosBar E ℚ)
    (σ : absoluteGaloisGroup ℚ) :
    (delta E Q : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = acao E σ Q-Q :=
  Classical.choose_spec (continuous_coboundary E Q) σ

theorem delta_mem_cobordos (E : WeierstrassCurve ℚ) (Q : PontosBar E ℚ) :
    delta E Q ∈ cobordos E := ⟨Q,delta_apply E Q⟩

/-- Selmer cocycles are continuous E[n]-valued cocycles satisfying the
original local triviality condition in the geometric E-module. -/
noncomputable def selmerZ (E : WeierstrassCurve ℚ) (n : ℕ) : AddSubgroup (cociclos E) :=
  shaZ E ⊓ layer (cociclos E) n

/-- Coboundaries in the finite coefficient module E[n]. -/
noncomputable def torsionB (E : WeierstrassCurve ℚ) (n : ℕ) : AddSubgroup (cociclos E) :=
  (layer (PontosBar E ℚ) n).map (delta E)

theorem torsionB_le (E : WeierstrassCurve ℚ) (n : ℕ) : torsionB E n ≤ selmerZ E n := by
  rintro g ⟨Q,hQ,rfl⟩
  constructor
  · exact cobordo_localmenteTrivial E (delta_mem_cobordos E Q)
  · change n • delta E Q = 0
    rw [←map_nsmul,show n • Q = 0 from hQ,map_zero]

/-- The elliptic Selmer group as local E[n]-cocycles modulo E[n]-coboundaries. -/
noncomputable abbrev EllipticSelmer (E : WeierstrassCurve ℚ) (n : ℕ) :=
  selmerZ E n ⧸ (torsionB E n).comap (selmerZ E n).subtype

/-- The source map to the actual subgroup Sha[n]. -/
noncomputable def selmerZToSha (E : WeierstrassCurve ℚ) (n : ℕ) :
    selmerZ E n →+ layer (sha E) n where
  toFun g := ⟨⟨QuotientAddGroup.mk' (cobordos E) g.val,
    ⟨g.val,g.property.1,rfl⟩⟩,by
      apply Subtype.ext
      change n • QuotientAddGroup.mk' (cobordos E) g.val = 0
      rw [←map_nsmul,show n • g.val = 0 from g.property.2,map_zero]⟩
  map_zero' := by apply Subtype.ext; apply Subtype.ext; exact map_zero _
  map_add' a b := by apply Subtype.ext; apply Subtype.ext; exact map_add _ _ _

theorem torsionB_in_kernel (E : WeierstrassCurve ℚ) (n : ℕ) :
    (torsionB E n).comap (selmerZ E n).subtype ≤ (selmerZToSha E n).ker := by
  intro g hg
  obtain ⟨Q,_,hQ⟩ := hg
  change selmerZToSha E n g = 0
  apply Subtype.ext
  apply Subtype.ext
  change QuotientAddGroup.mk' (cobordos E) g.val = 0
  apply (QuotientAddGroup.eq_zero_iff (N:=cobordos E) g.val).mpr
  change delta E Q = g.val at hQ
  rw [←hQ]
  exact delta_mem_cobordos E Q

/-- The map Selmer → Sha[n] on quotient classes, not a new abstract interface. -/
noncomputable def selmerToSha (E : WeierstrassCurve ℚ) (n : ℕ) :
    EllipticSelmer E n →+ layer (sha E) n :=
  QuotientAddGroup.lift _ (selmerZToSha E n) (torsionB_in_kernel E n)

theorem selmerToSha_surjective_of_division (E : WeierstrassCurve ℚ) (n : ℕ)
    (division : ∀ m : PontosBar E ℚ, ∃ q : PontosBar E ℚ, n • q = m) :
    Function.Surjective (selmerToSha E n) := by
  intro a
  obtain ⟨g,hg,hgn,hga⟩ := sha_n_lifts_to_local_elliptic_cocycle E n division a.val a.property
  have hN : n • g = 0 := by
    apply Subtype.ext
    funext σ
    exact hgn σ
  let z : selmerZ E n := ⟨g,⟨hg,hN⟩⟩
  refine ⟨QuotientAddGroup.mk' _ z,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hga

/-- Actual 2-primary surjectivity; the geometric condition is eliminated. -/
theorem selmer_two_pow_to_sha_surjective (E : WeierstrassCurve ℚ) [E.IsElliptic] (k : ℕ) :
    Function.Surjective (selmerToSha E (2^k)) :=
  selmerToSha_surjective_of_division E (2^k) (pontosBar_two_pow_divisible E k)

#print axioms delta
#print axioms delta_apply
#print axioms delta_mem_cobordos
#print axioms torsionB_le
#print axioms selmerZToSha
#print axioms torsionB_in_kernel
#print axioms selmerToSha
#print axioms selmerToSha_surjective_of_division
#print axioms selmer_two_pow_to_sha_surjective
end ATK.BSDEllipticSelmerQuotient
