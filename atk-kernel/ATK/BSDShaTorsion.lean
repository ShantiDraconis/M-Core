import ATK.BSDRefinada
import Mathlib.FieldTheory.Galois.Profinite
open Field Classical
open scoped BigOperators
namespace ATK.BSDShaTorsion
open ATK.BSDRefinada
theorem cocycle_torsion (E : WeierstrassCurve ℚ) (f : cociclos E) :
    ∃ n : ℕ, 0 < n ∧ n • f ∈ cobordos E := by
  classical
  let G := absoluteGaloisGroup ℚ
  let P := PontosBar E ℚ
  let F : G → P := f
  letI : CompactSpace G := by
    change CompactSpace (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    infer_instance
  have hf : IsLocallyConstant F := f.property.1
  have hc (g h : G) : F (g*h) = F g + acao E g (F h) := f.property.2 g h
  let T := Set.range F
  letI : Finite T := hf.range_finite
  letI : Fintype T := Fintype.ofFinite T
  letI : Nonempty T := ⟨⟨F 1, ⟨1,rfl⟩⟩⟩
  let s : P := ∑ x : T, x.val
  refine ⟨Fintype.card T, Fintype.card_pos, ?_⟩
  change ∃ m : P, ∀ g : G, ((Fintype.card T • f : cociclos E) : G → P) g = acao E g m - m
  refine ⟨-s, fun g => ?_⟩
  let A : T → T := fun y => ⟨F g + acao E g y.val, by
    obtain ⟨h,hh⟩ := y.property
    exact ⟨g*h, (hc g h).trans (by rw [hh])⟩⟩
  have hsurj : Function.Surjective A := by
    intro y
    obtain ⟨h,hh⟩ := y.property
    refine ⟨⟨F (g⁻¹*h), ⟨_,rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change F g + acao E g (F (g⁻¹*h)) = y.val
    rw [← hc g (g⁻¹*h)]
    simpa only [mul_inv_cancel_left] using hh
  let e : T ≃ T := Equiv.ofBijective A ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hs : (∑ x : T, (A x).val) = s := Equiv.sum_comp e (fun x => x.val)
  change (∑ x : T, (F g + acao E g x.val)) = s at hs
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum] at hs
  change Fintype.card T • F g + acao E g s = s at hs
  change Fintype.card T • F g = acao E g (-s) - -s
  rw [map_neg]
  exact (eq_sub_of_add_eq hs).trans (by abel)

theorem h1_torsion (E : WeierstrassCurve ℚ) (a : H1 E) :
    ∃ n : ℕ, 0 < n ∧ n • a = 0 := by
  classical
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (cobordos E) a
  obtain ⟨n, hn, hm⟩ := cocycle_torsion E f
  refine ⟨n,hn,?_⟩
  rw [← map_nsmul (QuotientAddGroup.mk' (cobordos E)) n f]
  exact (QuotientAddGroup.eq_zero_iff (N := cobordos E) (n • f)).mpr hm

theorem sha_torsion (E : WeierstrassCurve ℚ) (a : sha E) :
    ∃ n : ℕ, 0 < n ∧ n • a = 0 := by
  obtain ⟨n, hn, ha⟩ := h1_torsion E a.val
  exact ⟨n,hn,Subtype.ext ha⟩
#print axioms cocycle_torsion
#print axioms h1_torsion
#print axioms sha_torsion
end ATK.BSDShaTorsion
