import ATK.BSDEllipticSelmerSmoothNumbers20261230
open Field Classical WeierstrassCurve
namespace ATK.BSDEllipticKummerExact
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient
open ATK.BSDEllipticKummerRational ATK.BSDEllipticKummerGeometry ATK.BSDEllipticThreeDivisible

noncomputable abbrev RationalPoint (E : WeierstrassCurve ℚ) := (Affine.baseChange E ℚ).Point
noncomputable abbrev rationalInclusion (E : WeierstrassCurve ℚ) :=
  Affine.Point.baseChange (W':=E) ℚ (AlgebraicClosure ℚ)

/-- A division point over the actual algebraic closure supplies an actual
Selmer cocycle, not a postulated interface. -/
noncomputable def kummerZ (E : WeierstrassCurve ℚ) (n : ℕ)
    (P : RationalPoint E) (Q : PontosBar E ℚ)
    (hQ : n • Q = rationalInclusion E P) : selmerZ E n :=
  ⟨delta E Q,⟨cobordo_localmenteTrivial E (delta_mem_cobordos E Q),by
    change n • delta E Q = 0
    apply Subtype.ext
    funext σ
    change n • (delta E Q : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0
    rw [delta_apply,nsmul_sub,←map_nsmul,hQ,rational_point_fixed E P σ,sub_self]⟩⟩

noncomputable def kummerClass (E : WeierstrassCurve ℚ) (n : ℕ)
    (P : RationalPoint E) (Q : PontosBar E ℚ)
    (hQ : n • Q = rationalInclusion E P) : EllipticSelmer E n :=
  QuotientAddGroup.mk' _ (kummerZ E n P Q hQ)

theorem kummerClass_choice (E : WeierstrassCurve ℚ) (n : ℕ)
    (P : RationalPoint E) (Q R : PontosBar E ℚ)
    (hQ : n • Q = rationalInclusion E P) (hR : n • R = rationalInclusion E P) :
    kummerClass E n P Q hQ = kummerClass E n P R hR := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change delta E Q - delta E R ∈ torsionB E n
  refine ⟨Q-R,?_,map_sub (delta E) Q R⟩
  change n • (Q-R) = 0
  rw [nsmul_sub,hQ,hR,sub_self]

theorem kummerClass_add (E : WeierstrassCurve ℚ) (n : ℕ)
    (P P' : RationalPoint E) (Q Q' : PontosBar E ℚ)
    (hQ : n • Q = rationalInclusion E P) (hQ' : n • Q' = rationalInclusion E P') :
    kummerClass E n (P+P') (Q+Q') (by rw [nsmul_add,hQ,hQ',map_add]) =
      kummerClass E n P Q hQ + kummerClass E n P' Q' hQ' := by
  unfold kummerClass
  let mk := QuotientAddGroup.mk' ((torsionB E n).comap (selmerZ E n).subtype)
  have hz : kummerZ E n (P+P') (Q+Q') (by rw [nsmul_add,hQ,hQ',map_add]) =
      kummerZ E n P Q hQ + kummerZ E n P' Q' hQ' := by
    apply Subtype.ext
    exact map_add (delta E) Q Q'
  calc
    _ = mk (kummerZ E n P Q hQ + kummerZ E n P' Q' hQ') := congrArg mk hz
    _ = _ := map_add mk _ _

/-- Exact Kummer homomorphism on rational points, when actual n-division has
been established in the geometric curve. -/
noncomputable def kummerHom (E : WeierstrassCurve ℚ) (n : ℕ)
    (division : ∀ P : PontosBar E ℚ, ∃ Q : PontosBar E ℚ, n • Q = P) :
    RationalPoint E →+ EllipticSelmer E n where
  toFun P := kummerClass E n P (Classical.choose (division (rationalInclusion E P)))
    (Classical.choose_spec (division (rationalInclusion E P)))
  map_zero' := by
    rw [kummerClass_choice E n 0 _ 0 _ (by simp)]
    unfold kummerClass
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change delta E 0 ∈ torsionB E n
    rw [map_zero]
    exact (torsionB E n).zero_mem
  map_add' P P' := by
    let Q := Classical.choose (division (rationalInclusion E P))
    let Q' := Classical.choose (division (rationalInclusion E P'))
    have hQ := Classical.choose_spec (division (rationalInclusion E P))
    have hQ' := Classical.choose_spec (division (rationalInclusion E P'))
    rw [kummerClass_choice E n (P+P') _ (Q+Q') _ (by rw [nsmul_add,hQ,hQ',map_add])]
    exact kummerClass_add E n P P' Q Q' hQ hQ'

theorem kummerClass_eq_zero_iff (E : WeierstrassCurve ℚ) (n : ℕ)
    (P : RationalPoint E) (Q : PontosBar E ℚ) (hQ : n • Q = rationalInclusion E P) :
    kummerClass E n P Q hQ = 0 ↔ ∃ R : RationalPoint E, n • R = P := by
  rw [←kummer_kernel_rational E n P Q hQ]
  have hzero : kummerClass E n P Q hQ = 0 ↔ delta E Q ∈ torsionB E n :=
    QuotientAddGroup.eq_zero_iff (kummerZ E n P Q hQ)
  rw [hzero]
  constructor
  · rintro ⟨T,hT,he⟩
    refine ⟨T,hT,?_⟩
    intro σ
    have h := congrArg (fun c : cociclos E => (c : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ) he
    rw [delta_apply,delta_apply] at h
    exact h.symm
  · rintro ⟨T,hT,he⟩
    refine ⟨T,hT,?_⟩
    apply Subtype.ext
    funext σ
    rw [delta_apply,delta_apply,he σ]

/-- The kernel of the rational-point Kummer homomorphism is precisely nE(Q). -/
theorem kummerHom_ker (E : WeierstrassCurve ℚ) (n : ℕ)
    (division : ∀ P : PontosBar E ℚ, ∃ Q : PontosBar E ℚ, n • Q = P) :
    (kummerHom E n division).ker = (nsmulAddMonoidHom (α:=RationalPoint E) n).range := by
  ext P
  change kummerClass E n P (Classical.choose (division (rationalInclusion E P)))
    (Classical.choose_spec (division (rationalInclusion E P))) = 0 ↔
    ∃ R : RationalPoint E, n • R = P
  exact kummerClass_eq_zero_iff E n P _ _

/-- Injective quotient-map E(Q)/nE(Q) → Selmer. -/
noncomputable def kummerQuotient (E : WeierstrassCurve ℚ) (n : ℕ)
    (division : ∀ P : PontosBar E ℚ, ∃ Q : PontosBar E ℚ, n • Q = P) :
    (RationalPoint E ⧸ (nsmulAddMonoidHom (α:=RationalPoint E) n).range) →+
      EllipticSelmer E n :=
  QuotientAddGroup.lift _ (kummerHom E n division) (by rw [kummerHom_ker])

theorem kummerQuotient_injective (E : WeierstrassCurve ℚ) (n : ℕ)
    (division : ∀ P : PontosBar E ℚ, ∃ Q : PontosBar E ℚ, n • Q = P) :
    Function.Injective (kummerQuotient E n division) := by
  intro s t h
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective _ s
  obtain ⟨P',rfl⟩ := QuotientAddGroup.mk'_surjective _ t
  change kummerHom E n division P = kummerHom E n division P' at h
  have hsub : P-P' ∈ (kummerHom E n division).ker := by
    change kummerHom E n division (P-P') = 0
    rw [map_sub,h,sub_self]
  rw [kummerHom_ker] at hsub
  exact QuotientAddGroup.eq_iff_sub_mem.mpr hsub

#print axioms kummerZ
#print axioms kummerClass
#print axioms kummerClass_choice
#print axioms kummerClass_add
#print axioms kummerHom
#print axioms kummerClass_eq_zero_iff
#print axioms kummerHom_ker
#print axioms kummerQuotient
#print axioms kummerQuotient_injective
end ATK.BSDEllipticKummerExact
