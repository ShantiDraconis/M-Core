import ATK.BSDShaTorsion

open Field Classical
namespace ATK.BSDEllipticKummerLift
open ATK.BSDRefinada

/-- Exact cohomological lifting step for the native elliptic Galois module.
If the coboundary killing n*f has an n-division point q whose
coboundary is continuous, subtract it to get a cocycle valued in E[n].
The existence of division points and continuity are explicit obligations. -/
theorem kummer_adjust_cocycle (E : WeierstrassCurve ℚ) (n : ℕ)
    (f c : cociclos E) (q : PontosBar E ℚ)
    (hc : ∀ σ : absoluteGaloisGroup ℚ, (c : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ =
      acao E σ q - q)
    (hf : ∀ σ : absoluteGaloisGroup ℚ, n • (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ =
      acao E σ (n • q) - n • q) :
    ∃ g : cociclos E, (∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) ∧
      QuotientAddGroup.mk' (cobordos E) g = QuotientAddGroup.mk' (cobordos E) f := by
  classical
  refine ⟨f-c, ?_, ?_⟩
  · intro σ
    change n • ((f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ -
      (c : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ) = 0
    rw [nsmul_sub,hf,hc,nsmul_sub,map_nsmul,sub_self]
  · have hcb : c ∈ cobordos E := ⟨q,hc⟩
    have hz : QuotientAddGroup.mk' (cobordos E) c = 0 :=
      (QuotientAddGroup.eq_zero_iff (N:=cobordos E) c).mpr hcb
    rw [map_sub,hz,sub_zero]

/-- Exact step from a native n-torsion H¹ class to an E[n]-valued
cocycle, with the two geometric inputs still named. -/
theorem h1_torsion_lifts_to_elliptic_n_cocycle (E : WeierstrassCurve ℚ) (n : ℕ)
    (division : ∀ m : PontosBar E ℚ, ∃ q : PontosBar E ℚ, n • q = m)
    (continuousCoboundaries : ∀ q : PontosBar E ℚ, ∃ c : cociclos E,
      ∀ σ : absoluteGaloisGroup ℚ, (c : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ =
        acao E σ q-q)
    (a : H1 E) (ha : n • a = 0) :
    ∃ g : cociclos E, (∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) ∧
      QuotientAddGroup.mk' (cobordos E) g = a := by
  classical
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (cobordos E) a
  have hz : QuotientAddGroup.mk' (cobordos E) (n • f) = 0 := by
    rwa [map_nsmul]
  obtain ⟨m,hm⟩ := (QuotientAddGroup.eq_zero_iff (N:=cobordos E) (n • f)).mp hz
  obtain ⟨q,hq⟩ := division m
  obtain ⟨c,hc⟩ := continuousCoboundaries q
  apply kummer_adjust_cocycle E n f c q hc
  intro σ
  rw [hq]
  exact hm σ

#print axioms kummer_adjust_cocycle
#print axioms h1_torsion_lifts_to_elliptic_n_cocycle
end ATK.BSDEllipticKummerLift
