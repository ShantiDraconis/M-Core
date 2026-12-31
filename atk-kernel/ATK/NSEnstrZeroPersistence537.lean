import ATK.NSEnstrEnergyTail536

/-! Actual Fourier enstrophy: derive positivity on a hypothetical unbounded
maximal trajectory instead of assuming it. A zero-valued slice remains
a genuine zero-valued enstrophy slice in the subsequent attained window;
no limit zero or small value is identified with it. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Real Set Filter Topology
open ATK.LigacaoNS ATK.NSFourierBase ATK.NSEquacao ATK.NSRegular ATK.NSEnergia
  ATK.NSContinua ATK.NSEnstrCubicWiener536 ATK.NSEnstrEnergyTail536

namespace ATK.NSEnstrZeroPersistence537

/-- The exact native cubic differential bound implies forward persistence
of zero enstrophy on every attained finite interval, through a finite
compact-window linear envelope. No uniqueness of the PDE is assumed. -/
theorem zero_enstrophy_persists {c T : ℝ} {v : E3×ℝ→C3}
    (h : SolF c T v) {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T)
    (hz : Q 1 (fun ξ => v (ξ,s))=0) :
    Q 1 (fun ξ => v (ξ,t))=0 := by
  let x := fun q => Q 1 (fun ξ => v (ξ,q))
  let X' := fun q => ∫ ξ, ‖ξ‖^(2*1)*(2*inner ℝ (v (ξ,q)) (dv c v (ξ,q)))
  have hx0 (q : ℝ) : 0≤x q := Q_nonneg _ _
  have hsub : Icc s t ⊆ Icc 0 T := fun q hq => ⟨hs.trans hq.1,hq.2.trans ht⟩
  have hcont : ContinuousOn x (Icc s t) := (continuousOn_Q h 1).mono hsub
  obtain ⟨u,hu,humax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hcont
  let M := x u
  have hM : 0≤M := hx0 u
  let a := cubicK c*M^2
  have ha : 0≤a := by positivity [cubicK_pos h.hc]
  have hlin (q : ℝ) (hq : q∈Icc s t) : X' q≤a*x q := by
    have hqM : x q≤M := humax hq
    have hcubic := native_enstrophy_derivative_cubic h (hsub hq)
    change X' q≤cubicK c*(x q)^3 at hcubic
    have hpow := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hx0 q) hqM 2) (hx0 q)
    have hmul := mul_le_mul_of_nonneg_left hpow (cubicK_pos h.hc).le
    dsimp [a]
    calc X' q ≤ cubicK c*(x q)^3 := hcubic
      _ = cubicK c*((x q)^2*x q) := by ring
      _ ≤ cubicK c*(M^2*x q) := hmul
      _ = _ := by ring
  let F := fun q => Real.exp (-a*q)*x q
  let F' := fun q => Real.exp (-a*q)*(X' q-a*x q)
  have hd (q : ℝ) (hq : q∈Icc s t) : HasDerivWithinAt F (F' q) (Icc s t) q := by
    have h1 := (((hasDerivAt_id q).const_mul (-a)).exp).hasDerivWithinAt (s:=Icc s t)
    have h2 := (hasDerivWithinAt_Q h 1 (hsub hq)).mono hsub
    convert h1.mul h2 using 1 <;> (try rfl) <;> (try dsimp [F,F',x,X']) <;> ring
  have hdn (q : ℝ) (hq : q∈Icc s t) : F' q≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hlin q hq))
  have hanti : AntitoneOn F (Icc s t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (f':=F') (fun q hq => (hd q hq).continuousWithinAt) ?_ ?_
    · intro q hq
      exact (hd q (interior_subset hq)).mono interior_subset
    · intro q hq
      exact hdn q (interior_subset hq)
  have he := hanti ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst
  change Real.exp (-a*t)*x t≤Real.exp (-a*s)*x s at he
  change x s=0 at hz
  rw [hz,mul_zero] at he
  have he' : Real.exp (-a*t)*x t≤Real.exp (-a*t)*0 := by simpa using he
  exact le_antisymm (le_of_mul_le_mul_left he' (Real.exp_pos _)) (hx0 t)

/-- Unbounded enstrophy beyond every slice implies positivity at every
earlier slice. Thus positivity is no longer an independent gate. -/
theorem positive_enstrophy_of_unbounded {c τ : ℝ} {v : E3×ℝ→C3}
    (hsol : ∀ T, 0<T→T<τ→SolF c T v)
    (hblow : ∀ q∈Ico (0:ℝ) τ, ∀ B : ℝ, ∃ r∈Ico q τ, B<Q 1 (fun ξ => v (ξ,r))) :
    ∀ q∈Ico (0:ℝ) τ, 0<Q 1 (fun ξ => v (ξ,q)) := by
  intro q hq
  by_contra! hn
  have hz := le_antisymm hn (Q_nonneg 1 (fun ξ => v (ξ,q)))
  obtain ⟨r,hr,hpos⟩ := hblow q hq 0
  let T := (r+τ)/2
  have hrT : r<T := by dsimp [T]; linarith [hr.2]
  have hTτ : T<τ := by dsimp [T]; linarith [hr.2]
  have hT0 : 0<T := (hq.1.trans hr.1).trans_lt hrT
  have he := zero_enstrophy_persists (hsol T hT0 hTτ) hq.1 hr.1 hrT.le hz
  rw [he] at hpos
  exact (lt_irrefl _ hpos)

/-- The round-536 physical kinetic window consequence now needs only the
hypothetical unbounded maximal trajectory, not a new positivity hypothesis. -/
theorem necessary_energy_tail_without_positivity {c τ : ℝ} {v : E3×ℝ→C3} (hc : 0<c)
    (hsol : ∀ T, 0<T→T<τ→SolF c T v)
    (hblow : ∀ q∈Ico (0:ℝ) τ, ∀ B : ℝ, ∃ r∈Ico q τ, B<Q 1 (fun ξ => v (ξ,r)))
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t<τ) :
    (4*c/sqrt (2*cubicK c))*(sqrt (τ-s)-sqrt (τ-t)) ≤
      Q 0 (fun ξ => v (ξ,s))-Q 0 (fun ξ => v (ξ,t)) :=
  necessary_energy_tail_of_blowup hc hsol
    (positive_enstrophy_of_unbounded hsol hblow) hblow hs hst ht

#print axioms zero_enstrophy_persists
#print axioms positive_enstrophy_of_unbounded
#print axioms necessary_energy_tail_without_positivity
end ATK.NSEnstrZeroPersistence537
