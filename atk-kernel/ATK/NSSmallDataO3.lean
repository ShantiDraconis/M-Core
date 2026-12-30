import ATK.NSClassicalConsumers
import ATK.NSTerminalLocalDischarge
import Mathlib.Analysis.Calculus.MeanValue

/-! A sufficient, explicit large-viscosity/small Fourier moment condition
for the genuine whole-space Clay model. No torus Poincaré inequality.
This is not the general O3 theorem. -/

open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia
namespace ATK.NSSmallDataO3

/-- Energy–enstrophy interpolation by Cauchy–Schwarz in Fourier space. -/
theorem q1_sq_le {f : E3 → C3} (hf : Continuous f) {C : ℝ} (h : Cota 4 C f) :
    Q 1 f ^ 2 ≤ Q 0 f * Q 2 f := by
  let g : E3 → ℝ := fun ξ => ‖f ξ‖
  let k : E3 → ℝ := fun ξ => ‖ξ‖ ^ 2 * ‖f ξ‖
  have hg : Continuous g := hf.norm
  have hk : Continuous k := (continuous_norm.pow 2).mul hf.norm
  have hgi : Integrable fun ξ => g ξ ^ 2 := by
    simpa [g] using (integrable_Q (k := 0) (by norm_num) hf h)
  have hki : Integrable fun ξ => k ξ ^ 2 := by
    convert integrable_Q (k := 2) (by norm_num) hf h using 1
    funext ξ
    simp only [k]
    ring
  have hs := ATK.NSUnico.cs hg.aestronglyMeasurable hk.aestronglyMeasurable hgi hki
  have h0 : (∫ ξ, g ξ ^ 2) = Q 0 f := by simp [g,Q]
  have h2 : (∫ ξ, k ξ ^ 2) = Q 2 f := by
    unfold Q
    congr 1
    funext ξ
    simp only [k]
    ring
  have h1 : (∫ ξ, |g ξ * k ξ|) = Q 1 f := by
    unfold Q
    congr 1
    funext ξ
    rw [abs_of_nonneg (by positivity : 0 ≤ g ξ * k ξ)]
    simp only [g,k]
    ring
  rw [h0,h2,h1] at hs
  calc Q 1 f ^ 2 ≤ (sqrt (Q 0 f) * sqrt (Q 2 f)) ^ 2 :=
    pow_le_pow_left₀ (Q_nonneg _ _) hs _
    _ = Q 0 f * Q 2 f := by rw [mul_pow,sq_sqrt (Q_nonneg _ _),sq_sqrt (Q_nonneg _ _)]

/-- An explicit scalar upper bound on the nonlinear enstrophy growth. -/
theorem derivative_bound {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ ξ, ‖ξ‖ ^ (2 * 1) * (2 * inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) ≤
      -c * Q 2 (fun ξ => v (ξ,t)) +
        16 * π ^ 2 * L1 (fun ξ => v (ξ,t)) ^ 2 * Q 1 (fun ξ => v (ξ,t)) / c := by
  let L := L1 (fun ξ => v (ξ,t))
  let q1 := Q 1 (fun ξ => v (ξ,t))
  let q2 := Q 2 (fun ξ => v (ξ,t))
  have hc := h.hc
  have hL : 0 ≤ L := L1_nonneg _
  by_cases hz : L = 0
  · have h1 := enstrofia_deriv_le h ht zero_lt_one
    change _ ≤ -(2*c)*q2 + 4*π*(L*(1*q2+q1/1)) at h1
    change _ ≤ -c*q2+16*π^2*L^2*q1/c
    rw [hz] at h1 ⊢
    have hq2 := Q_nonneg 2 (fun ξ => v (ξ,t))
    have hcq : 0 ≤ c*q2 := mul_nonneg hc.le hq2
    simp at h1 ⊢
    linarith
  · have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hz)
    let μ := c / (4 * π * L)
    have hμ : 0 < μ := by dsimp [μ]; positivity
    have h1 := enstrofia_deriv_le h ht hμ
    change _ ≤ -(2*c)*q2 + 4*π*(L*(μ*q2+q1/μ)) at h1
    change _ ≤ -c*q2+16*π^2*L^2*q1/c
    convert h1 using 1
    dsimp [μ]
    field_simp
    <;> ring

/-- At the boundary Q₁=M, energy Q₀≤M forces Q₂≥Q₀ and Q₂>0,
so if c²>32π²(I₁+1)M the derivative is strictly negative. -/
theorem derivative_negative_at_boundary {c T M : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) (hM : 0 < M)
    (hsmall : 32 * π ^ 2 * (I₁ + 1) * M < c ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) (henergy : Q 0 (fun ξ => v (ξ,t)) ≤ M)
    (hboundary : Q 1 (fun ξ => v (ξ,t)) = M) :
    (∫ ξ, ‖ξ‖ ^ (2 * 1) * (2 * inner ℝ (v (ξ,t)) (dv c v (ξ,t)))) < 0 := by
  let f := fun ξ => v (ξ,t)
  let L := L1 f
  let q0 := Q 0 f
  let q1 := Q 1 f
  let q2 := Q 2 f
  have hc := h.hc
  obtain ⟨C,hC⟩ := h.pesos 4
  have hcs := q1_sq_le (h.cont_slice ht) (hC t ht)
  change q1 ^ 2 ≤ q0*q2 at hcs
  change q1 = M at hboundary
  rw [hboundary] at hcs
  have hq0 : 0 ≤ q0 := Q_nonneg _ _
  have hq2 : 0 ≤ q2 := Q_nonneg _ _
  have hq2pos : 0 < q2 := by
    by_contra! hz
    have heq : q2 = 0 := le_antisymm hz hq2
    rw [heq,mul_zero] at hcs
    exact (not_le.mpr (sq_pos_of_pos hM)) hcs
  have hM2 : M ≤ q2 := by
    have h := mul_le_mul_of_nonneg_right henergy hq2
    change q0*q2 ≤ M*q2 at h
    have h' : M*M ≤ M*q2 := by linarith
    exact le_of_mul_le_mul_left h' hM
  have hQ0 : q0 ≤ q2 := henergy.trans hM2
  have hI : 0 ≤ I₁+1 := by linarith [I₁_nonneg]
  have hL := L1_sq_le (h.cont_slice ht) (hC t ht) zero_lt_one
  change L^2 ≤ ((1:ℝ)^3)⁻¹*(I₁+1)*(q0+1^4*q2) at hL
  norm_num at hL
  have hL' : L ^ 2 ≤ 2*(I₁+1)*q2 := by
    calc L^2 ≤ (I₁+1)*(q0+q2) := hL
      _ ≤ (I₁+1)*(q2+q2) := mul_le_mul_of_nonneg_left (add_le_add_left hQ0 _) hI
      _ = _ := by ring
  have hd := derivative_bound h ht
  change _ ≤ -c*q2+16*π^2*L^2*q1/c at hd
  rw [hboundary] at hd
  have hLmul : 16*π^2*L^2*M ≤ (32*π^2*(I₁+1)*M)*q2 := by
    have hi := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL' hM.le)
      (by positivity : 0 ≤ 16*π^2)
    convert hi using 1 <;> ring
  have hm := lt_of_le_of_lt hLmul (mul_lt_mul_of_pos_right hsmall hq2pos)
  have hx : 16*π^2*L^2*M/c < c*q2 := by
    rw [div_lt_iff₀ hc]
    convert hm using 1 <;> ring
  linarith

/-- Whole-interval uniform Q₁ bound for every Fourier solution satisfying
a concrete initial smallness inequality. -/
theorem fourier_barrier {c T M : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) (hM : 0 < M)
    (hsmall : 32 * π ^ 2 * (I₁ + 1) * M < c ^ 2)
    (hA : Q 0 (fun ξ => v (ξ,0)) ≤ M)
    (hQ : Q 1 (fun ξ => v (ξ,0)) ≤ M) :
    ∀ t ∈ Icc 0 T, Q 1 (fun ξ => v (ξ,t)) ≤ M := by
  let y := fun t => Q 1 (fun ξ => v (ξ,t))
  let y' := fun t => ∫ ξ, ‖ξ‖ ^ (2 * 1) * (2 * inner ℝ (v (ξ,t)) (dv c v (ξ,t)))
  have hc : ContinuousOn y (Icc 0 T) := continuousOn_Q h 1
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ici t) t := by
    intro t ht
    have hlocal : Icc (0:ℝ) T ∈ 𝓝[Ici t] t := by
      refine mem_nhdsWithin.mpr ⟨Iio T,isOpen_Iio,ht.2,?_⟩
      intro s hs
      exact ⟨ht.1.trans hs.2,hs.1.le⟩
    exact (hasDerivWithinAt_Q h 1 (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hlocal
  have hb : ∀ t ∈ Ico 0 T, y t = M → y' t < 0 := by
    intro t ht heq
    exact derivative_negative_at_boundary h hM hsmall (Ico_subset_Icc_self ht)
      ((energia_decresce h (Ico_subset_Icc_self ht)).trans hA) heq
  exact fun t ht => image_le_of_deriv_right_lt_deriv_boundary hc hd hQ
    (B := fun _ => M) (B' := fun _ => 0) (fun t => hasDerivAt_const t M)
    (fun t ht heq => hb t ht heq) ht

/-- Concrete condition on the initial Fourier moments, not a Navier–Stokes
conclusion or a bound hypothesized along a trajectory. -/
def SmallData (ν : ℝ) (S : SchwartzMap E3 E3) : Prop :=
  ∃ M : ℝ, 0 < M ∧ Q 0 (v0S S) ≤ M ∧ Q 1 (v0S S) ≤ M ∧
    32 * π ^ 2 * (I₁ + 1) * M < (4 * π ^ 2 * ν) ^ 2

/-- Exact physical O3 consumer specialized to small-data class. -/
theorem O3_small (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) (small : SmallData ν S)
    {T : ℝ} (hT : modeloNS.SmoothOn (ν,(S : E3 → E3)) T) :
    ∃ B, ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B := by
  obtain ⟨M,hM,hA,hQ,hsmall⟩ := small
  obtain ⟨U,P,hU⟩ := hT
  refine ⟨4*π^2*M,fun t ht => ?_⟩
  obtain ⟨T',ht',v,hv,hd,hh⟩ :=
    ATK.NSClassicalConsumers.fourier_ext_before hν S hdiv hU ht
  have hpos := ht.1.trans_lt ht'
  have hF := solF_of_sol hν hpos hv hd hh
  have hlocal := solucaoLocal_de_sol hν hpos hv hd hh
  obtain ⟨R,hR⟩ := hv.cota
  have hinit : (fun ξ => v (ξ,0)) = (v0S S : E3 → C3) :=
    funext fun ξ => sol_zero hpos.le hv ξ
  have hB : ∀ x, ∀ s ∈ Icc 0 t, ‖Ufis v (x,s)‖ ≤ R * Kp 4 :=
    fun x s _ => norm_Ufis_le hv hF hR x s
  rw [ATK.NSTerminalLocalDischarge.model_enstrophy_eq hν hlocal ⟨ht.1,ht'⟩ hB,
    enstrofia_eq_Q hF ⟨ht.1,ht'.le⟩]
  have hb := fourier_barrier hF hM hsmall (by rwa [hinit]) (by rwa [hinit])
  exact mul_le_mul_of_nonneg_left (hb t ⟨ht.1,ht'.le⟩) (by positivity)

/-- This is an actual quantitative sufficient class: every fixed Schwartz
datum satisfies the explicit smallness condition at sufficiently large ν. -/
theorem small_large_viscosity (S : SchwartzMap E3 E3) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν ≥ ν₀, SmallData ν S := by
  let M := Q 0 (v0S S) + Q 1 (v0S S) + 1
  have hA := Q_nonneg 0 (v0S S)
  have hQ := Q_nonneg 1 (v0S S)
  have hM : 0 < M := by dsimp [M]; linarith
  let K := 32*π^2*(I₁+1)*M
  have hK : 0 ≤ K := by dsimp [K]; positivity [I₁_nonneg]
  let ν₀ := (K+1)/(4*π^2)
  have hp : 0 < 4*π^2 := by positivity
  have hν₀ : 0 < ν₀ := by dsimp [ν₀]; positivity
  refine ⟨ν₀,hν₀,fun ν hν => ⟨M,hM,?_,?_,?_⟩⟩
  · dsimp [M]; linarith
  · dsimp [M]; linarith
  · change K < (4*π^2*ν)^2
    have hmul := mul_le_mul_of_nonneg_left hν hp.le
    have hid : 4*π^2*ν₀ = K+1 := by dsimp [ν₀]; field_simp
    rw [hid] at hmul
    have hsq := pow_le_pow_left₀ (by linarith [hK] : 0 ≤ K+1) hmul 2
    nlinarith [sq_nonneg K]

theorem global_small (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) (small : SmallData ν S) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  by_contra hn
  obtain ⟨T,hT,hs,hblow⟩ := (EnstrophyBlowupCriterion_iff_classical modeloNS).mp ATK.NSCriterio.criterio (ν,(S : E3 → E3))
    ⟨hν,⟨S,rfl⟩,hdiv⟩ hn
  obtain ⟨B,hB⟩ := O3_small ν hν S hdiv small hs
  obtain ⟨t,ht,hlt⟩ := hblow B
  exact (not_lt_of_ge (hB t ht)) hlt

/-- Remaining O3 domain now excludes small data in addition to zero and
short horizons, at the original (ν,S) physical quantities. -/
def O3BeyondSmallPicard : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3), (∀ x, div S x = 0) →
    (S : E3 → E3) ≠ (fun _ => 0) → ¬ SmallData ν S →
    ∀ T : ℝ, T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ < T →
      modeloNS.SmoothOn (ν,(S : E3 → E3)) T →
      ∃ B, ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B

theorem O3_iff_beyond_small_picard :
    EnstrophyAPrioriBoundQ modeloNS ↔ O3BeyondSmallPicard := by
  constructor
  · intro h ν hν S hdiv hz hs T ht hT
    exact (EnstrophyAPrioriBound_iff_real modeloNS).mp h _ ⟨hν,⟨S,rfl⟩,hdiv⟩ T ((T₀_pos (dadoNS ν hν S).hc _).trans ht) hT
  · intro h
    apply ATK.NSTerminalLocalDischarge.O3_iff_beyond_picard.mpr
    intro ν hν S hdiv hz T ht hT
    by_cases hs : SmallData ν S
    · exact O3_small ν hν S hdiv hs hT
    · exact h ν hν S hdiv hz hs T ht hT

theorem clayA_of_beyond_small_picard (h : O3BeyondSmallPicard) :
    ClayStatementA modeloNS :=
  ns_conditional ATK.NSCriterio.criterio (O3_iff_beyond_small_picard.mpr h)

end ATK.NSSmallDataO3
#print axioms ATK.NSSmallDataO3.q1_sq_le
#print axioms ATK.NSSmallDataO3.derivative_bound
#print axioms ATK.NSSmallDataO3.derivative_negative_at_boundary
#print axioms ATK.NSSmallDataO3.fourier_barrier
#print axioms ATK.NSSmallDataO3.O3_small
#print axioms ATK.NSSmallDataO3.small_large_viscosity
#print axioms ATK.NSSmallDataO3.global_small
#print axioms ATK.NSSmallDataO3.O3_iff_beyond_small_picard
#print axioms ATK.NSSmallDataO3.clayA_of_beyond_small_picard
