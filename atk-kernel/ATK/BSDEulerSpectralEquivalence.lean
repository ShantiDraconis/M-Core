import ATK.BSDEulerReciprocalRoots

/-! Spectral characterization of the real quadratic Hasse bound, including
the double-root boundary. The quantified roots are those of the monic
reciprocal polynomial, not those of the local factor. -/
noncomputable section
namespace ATK.BSDEulerReciprocalRoots

theorem monic_factorization (a q : ℝ) (h : a^2 ≤ 4*q) (z : ℂ) :
    z^2-(a:ℂ)*z+(q:ℂ) = (z-alpha a q)*(z-beta a q) := by
  rw [← sum_roots a q,← product_roots a q h]
  ring

theorem monic_root_norm (a q : ℝ) (h : a^2 ≤ 4*q) (z : ℂ)
    (hz : z^2-(a:ℂ)*z+(q:ℂ)=0) : ‖z‖ = Real.sqrt q := by
  rw [monic_factorization a q h z,mul_eq_zero] at hz
  rcases hz with hα | hβ
  · rw [sub_eq_zero.mp hα]
    exact (norms a q h).1
  · rw [sub_eq_zero.mp hβ]
    exact (norms a q h).2

theorem hasse_of_monic_root_norm (a q : ℝ) (hq : 0 ≤ q)
    (hroot : ∀ z : ℂ, z^2-(a:ℂ)*z+(q:ℂ)=0 → ‖z‖ = Real.sqrt q) :
    a^2 ≤ 4*q := by
  by_contra! h
  let d := Real.sqrt (a^2-4*q)
  have hd : d^2 = a^2-4*q := Real.sq_sqrt (by linarith)
  let x := (a+d)/2
  let y := (a-d)/2
  have hx : x^2-a*x+q = 0 := by dsimp [x]; nlinarith only [hd]
  have hy : y^2-a*y+q = 0 := by dsimp [y]; nlinarith only [hd]
  have hcx : (x:ℂ)^2-(a:ℂ)*(x:ℂ)+(q:ℂ)=0 := by exact_mod_cast hx
  have hcy : (y:ℂ)^2-(a:ℂ)*(y:ℂ)+(q:ℂ)=0 := by exact_mod_cast hy
  have hxnorm : |x| = Real.sqrt q := by
    simpa [Complex.norm_real] using hroot (x:ℂ) hcx
  have hynorm : |y| = Real.sqrt q := by
    simpa [Complex.norm_real] using hroot (y:ℂ) hcy
  have hs : x+y=a := by dsimp [x,y]; ring
  have ha : |a| ≤ 2*Real.sqrt q := by
    rw [← hs]
    calc |x+y| ≤ |x|+|y| := abs_add_le _ _
      _ = 2*Real.sqrt q := by rw [hxnorm,hynorm]; ring
  have hsq : |a|^2 ≤ (2*Real.sqrt q)^2 :=
    pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hq] at hsq
  linarith

theorem hasse_iff_monic_root_norm (a q : ℝ) (hq : 0 ≤ q) :
    a^2 ≤ 4*q ↔ ∀ z : ℂ, z^2-(a:ℂ)*z+(q:ℂ)=0 → ‖z‖ = Real.sqrt q :=
  ⟨fun h z hz => monic_root_norm a q h z hz,
    hasse_of_monic_root_norm a q hq⟩

/-- The exact real Hasse inequality as stated in the D1 pilot E32. -/
theorem hasse_abs_to_spectral (a q : ℝ) (hq : 0 ≤ q)
    (h : |a| ≤ 2*Real.sqrt q) :
    ‖alpha a q‖ = Real.sqrt q ∧ ‖beta a q‖ = Real.sqrt q ∧
    ∀ T : ℂ, 1-(a:ℂ)*T+(q:ℂ)*T^2 = (1-alpha a q*T)*(1-beta a q*T) := by
  have hs := pow_le_pow_left₀ (abs_nonneg a) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hq] at hs
  have hsq : a^2 ≤ 4*q := by linarith
  exact ⟨(norms a q hsq).1,(norms a q hsq).2,local_factorization a q hsq⟩

theorem pilot_e32_local (q N : ℕ) (hodd : Odd q)
    (h : |(q:ℝ)+1-(N:ℝ)| ≤ 2*Real.sqrt (q:ℝ)) :
    let a : ℝ := (q:ℝ)+1-(N:ℝ)
    ‖alpha a q‖ = Real.sqrt q ∧ ‖beta a q‖ = Real.sqrt q ∧
    ∀ T : ℂ, 1-(a:ℂ)*T+(q:ℂ)*T^2 = (1-alpha a q*T)*(1-beta a q*T) :=
  hasse_abs_to_spectral _ _ (Nat.cast_nonneg q) h
end ATK.BSDEulerReciprocalRoots
#print axioms ATK.BSDEulerReciprocalRoots.monic_factorization
#print axioms ATK.BSDEulerReciprocalRoots.monic_root_norm
#print axioms ATK.BSDEulerReciprocalRoots.hasse_of_monic_root_norm
#print axioms ATK.BSDEulerReciprocalRoots.hasse_iff_monic_root_norm

#print axioms ATK.BSDEulerReciprocalRoots.hasse_abs_to_spectral
#print axioms ATK.BSDEulerReciprocalRoots.pilot_e32_local
