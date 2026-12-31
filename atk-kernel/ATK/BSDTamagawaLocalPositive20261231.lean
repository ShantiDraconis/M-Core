import ATK.BSDTamagawaFiniteIndex20261231

namespace ATK.BSDTamagawaLocalPositive
open WeierstrassCurve IsLocalRing
open ATK.BSDTamagawaFiniteIndex ATK.BSDRefinada
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Algebra R K] [IsFractionRing R K] [DecidableEq K]
variable (v : Valuation K Γ) (hv : v.Integers R) (W : WeierstrassCurve K)

include hv in
/-- The original local BSD component index is positive for every elliptic
curve over a DVR with finite residue field, including bad reduction. -/
theorem tamagawaLocal_pos [W.IsElliptic] : 0 < tamagawaLocal R W := by
  have hW : (W.minimal R).IsElliptic := by unfold WeierstrassCurve.minimal; infer_instance
  let δ := (integralModel R (W.minimal R)).Δ
  have hδ : algebraMap R K δ = (W.minimal R).Δ := integralModel_Δ_eq _ _
  have hΔ : (W.minimal R).Δ ≠ 0 := (W.minimal R).isUnit_Δ.ne_zero
  have hδn : δ ≠ 0 := by
    intro h; apply hΔ; rw [← hδ,h,map_zero]
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let c := δ * π
  let I : Ideal R := Ideal.span {c}
  have hcn : c ≠ 0 := mul_ne_zero hδn hπ.ne_zero
  have hIn : I ≠ ⊥ := by rwa [show I = Ideal.span {c} from rfl, Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨m,hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hIn hπ
  have hIm : I = maximalIdeal R ^ m := by rw [hm, hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  letI : Finite (R ⧸ I) := by rw [hIm]; infer_instance
  have hD : v (W.minimal R).Δ ≠ 0 := (v.ne_zero_iff).mpr hΔ
  apply finite_index_of_precision R v hv W I _ hD
  intro t ht
  have hcd : c ∣ t := Ideal.mem_span_singleton.mp ht
  have hle := hv.le_of_dvd hcd
  have hcv : v (algebraMap R K c) < v (W.minimal R).Δ := by
    rw [show c = δ*π from rfl, map_mul, v.map_mul,hδ]
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr hD) (hv.valuation_irreducible_lt_one hπ)
  exact hle.trans_lt hcv

#print axioms tamagawaLocal_pos
end ATK.BSDTamagawaLocalPositive
