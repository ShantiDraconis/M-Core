import ATK.BSDEllipticCoboundaryContinuity20261230
open Field Classical
namespace ATK.BSDEllipticSelmerLocalLift
open ATK.BSDRefinada ATK.BSDEllipticCoboundaryContinuity

/-- Explicit locally trivial E[n]-valued representative of an actual Sha[n]
class. Global division remains the sole extra producer, and this theorem
does not assert finiteness of the elliptic Selmer group. -/
theorem sha_n_lifts_to_local_elliptic_cocycle (E : WeierstrassCurve ℚ) (n : ℕ)
    (division : ∀ m : PontosBar E ℚ, ∃ q : PontosBar E ℚ, n • q = m)
    (a : sha E) (ha : n • a = 0) :
    ∃ g : cociclos E, g ∈ shaZ E ∧
      (∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) ∧
      QuotientAddGroup.mk' (cobordos E) g = a.val := by
  classical
  obtain ⟨f,hf,hfa⟩ := (show a.val ∈ (shaZ E).map (QuotientAddGroup.mk' (cobordos E)) from a.property)
  have ha' : n • a.val = 0 := congrArg (fun x : sha E => x.val) ha
  have hz : QuotientAddGroup.mk' (cobordos E) (n • f) = 0 := by
    rw [map_nsmul,hfa,ha']
  obtain ⟨m,hm⟩ := (QuotientAddGroup.eq_zero_iff (N:=cobordos E) (n • f)).mp hz
  obtain ⟨q,hq⟩ := division m
  obtain ⟨c,hc⟩ := continuous_coboundary E q
  have hcb : c ∈ cobordos E := ⟨q,hc⟩
  have hcZ : c ∈ shaZ E := cobordo_localmenteTrivial E hcb
  refine ⟨f-c,(shaZ E).sub_mem hf hcZ, ?_,?_⟩
  · intro σ
    change n • ((f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ -
      (c : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ) = 0
    have hfm : n • (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ =
        acao E σ (n•q) - n•q := by rw [hq]; exact hm σ
    rw [nsmul_sub,hfm,hc,nsmul_sub,map_nsmul,sub_self]
  · have hc0 : QuotientAddGroup.mk' (cobordos E) c = 0 :=
      (QuotientAddGroup.eq_zero_iff (N:=cobordos E) c).mpr hcb
    rw [map_sub,hc0,sub_zero,hfa]
#print axioms sha_n_lifts_to_local_elliptic_cocycle
end ATK.BSDEllipticSelmerLocalLift
