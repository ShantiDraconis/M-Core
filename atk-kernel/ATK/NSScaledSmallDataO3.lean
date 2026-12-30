import ATK.NSEnstrThreshold

/-! Real three-space Navier–Stokes: scale-sensitive Fourier smallness
sufficient for O3. Preserves the previous r=1 sufficient condition. -/
open MeasureTheory Set Real Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia
namespace ATK.NSScaledSmallDataO3

theorem fourier_barrier_scaled {c T A E r : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) (hA : 0 < A) (hE : 0 < E) (hr : 0 < r)
    (hscale : A ≤ r^2 * E)
    (hsmall : 32 * π ^ 2 * (I₁ + 1) * r * E < c ^ 2)
    (hQ0 : Q 0 (fun ξ => v (ξ,0)) ≤ A)
    (hQ1 : Q 1 (fun ξ => v (ξ,0)) ≤ E) :
    ∀ t ∈ Icc 0 T, Q 1 (fun ξ => v (ξ,t)) ≤ E := by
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
  have hb : ∀ t ∈ Ico 0 T, y t = E → y' t < 0 := by
    intro t ht heq
    exact ATK.NSEnstrThreshold.derivative_negative_at_boundary h (Ico_subset_Icc_self ht)
      hE hA hr hscale hsmall ((energia_decresce h (Ico_subset_Icc_self ht)).trans hQ0) heq
  exact fun t ht => image_le_of_deriv_right_lt_deriv_boundary hc hd hQ1
    (B := fun _ => E) (B' := fun _ => 0) (fun t => hasDerivAt_const t E)
    (fun t ht heq => hb t ht heq) ht

def ScaledSmallData (ν : ℝ) (S : SchwartzMap E3 E3) : Prop :=
  ∃ A E r : ℝ, 0 < A ∧ 0 < E ∧ 0 < r ∧
    Q 0 (v0S S) ≤ A ∧ Q 1 (v0S S) ≤ E ∧ A ≤ r^2 * E ∧
      32 * π ^ 2 * (I₁ + 1) * r * E < (4 * π ^ 2 * ν) ^ 2

theorem smallData_implies_scaled (ν : ℝ) (S : SchwartzMap E3 E3)
    (h : ATK.NSSmallDataO3.SmallData ν S) : ScaledSmallData ν S := by
  obtain ⟨M,hM,hA,hQ,hs⟩ := h
  exact ⟨M,M,1,hM,hM,one_pos,hA,hQ,by simp,by simpa using hs⟩

/-- Optimize the scale r by choosing sqrt(A/E). This eliminates the parameter
r and expresses the criterion entirely in terms of the product A E. -/
theorem scaled_iff_product (ν : ℝ) (S : SchwartzMap E3 E3) :
    ScaledSmallData ν S ↔
      ∃ A E : ℝ, 0 < A ∧ 0 < E ∧ Q 0 (v0S S) ≤ A ∧ Q 1 (v0S S) ≤ E ∧
        32 * π ^ 2 * (I₁ + 1) * sqrt (A*E) < (4 * π ^ 2 * ν)^2 := by
  constructor
  · rintro ⟨A,E,r,hA,hE,hr,hQ0,hQ1,hscale,hs⟩
    have hp : A*E ≤ (r*E)^2 := by
      have hh := mul_le_mul_of_nonneg_right hscale hE.le
      convert hh using 1 <;> ring
    have hh : sqrt (A*E) ≤ r*E := by
      rw [← sqrt_sq (mul_nonneg hr.le hE.le)]
      exact sqrt_le_sqrt hp
    refine ⟨A,E,hA,hE,hQ0,hQ1,?_⟩
    have hC : 0 ≤ 32 * π ^ 2 * (I₁ + 1) := by positivity [I₁_nonneg]
    calc 32 * π ^ 2 * (I₁ + 1) * sqrt (A*E)
        ≤ 32 * π ^ 2 * (I₁ + 1) * (r*E) := mul_le_mul_of_nonneg_left hh hC
      _ = 32 * π ^ 2 * (I₁ + 1) * r * E := by ring
      _ < _ := hs
  · rintro ⟨A,E,hA,hE,hQ0,hQ1,hs⟩
    let r := sqrt (A*E) / E
    have hr : 0 < r := by dsimp [r]; positivity
    have hsq : sqrt (A*E)^2 = A*E := sq_sqrt (by positivity)
    have hrE : r*E = sqrt (A*E) := by dsimp [r]; field_simp
    have hscale : A ≤ r^2*E := by
      have heq : A = r^2*E := by
        dsimp [r]
        rw [div_pow,hsq]
        field_simp
      exact heq.le
    refine ⟨A,E,r,hA,hE,hr,hQ0,hQ1,hscale,?_⟩
    rw [mul_assoc (32 * π ^ 2 * (I₁ + 1)) r E,hrE]
    exact hs

/-- The two upper-bound parameters can also be eliminated: strictness
allows enlarging the two nonnegative moments by a positive epsilon. -/
theorem scaled_iff_initial_product (ν : ℝ) (S : SchwartzMap E3 E3) :
    ScaledSmallData ν S ↔
      32 * π ^ 2 * (I₁ + 1) * sqrt (Q 0 (v0S S) * Q 1 (v0S S)) <
        (4 * π ^ 2 * ν)^2 := by
  rw [scaled_iff_product]
  let a := Q 0 (v0S S)
  let b := Q 1 (v0S S)
  have ha : 0 ≤ a := Q_nonneg _ _
  have hb : 0 ≤ b := Q_nonneg _ _
  have hC : 0 ≤ 32 * π^2*(I₁+1) := by positivity [I₁_nonneg]
  constructor
  · rintro ⟨A,E,hA,hE,hQA,hQE,hs⟩
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (mul_le_mul hQA hQE hb hA.le)) hC).trans_lt hs
  · intro h
    let f : ℝ → ℝ := fun d => 32*π^2*(I₁+1)*sqrt ((a+d)*(b+d))
    have hc : Continuous f := continuous_const.mul
      (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul
      (continuous_const.add continuous_id)))
    have hz : f 0 < (4*π^2*ν)^2 := by simpa [f,a,b] using h
    have he : ∀ᶠ d in 𝓝 0, f d < (4*π^2*ν)^2 :=
      hc.continuousAt (gt_mem_nhds hz)
    have he' : ∀ᶠ d in 𝓝[Ioi (0:ℝ)] 0, f d < (4*π^2*ν)^2 :=
      he.filter_mono nhdsWithin_le_nhds
    have hd : ∀ᶠ d in 𝓝[Ioi (0:ℝ)] 0, 0 < d := self_mem_nhdsWithin
    obtain ⟨d,hdf,hdp⟩ := (he'.and hd).exists
    exact ⟨a+d,b+d,by linarith,by linarith,by linarith,by linarith,hdf⟩

theorem O3_scaled_small (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) (small : ScaledSmallData ν S)
    {T : ℝ} (hT : modeloNS.SmoothOn (ν,(S : E3 → E3)) T) :
    ∃ B, ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B := by
  obtain ⟨A,E,r,hA,hE,hr,hQ0,hQ1,hscale,hsmall⟩ := small
  obtain ⟨U,P,hU⟩ := hT
  refine ⟨4*π^2*E,fun t ht => ?_⟩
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
  have hb := fourier_barrier_scaled hF hA hE hr hscale hsmall
    (by rwa [hinit]) (by rwa [hinit])
  exact mul_le_mul_of_nonneg_left (hb t ⟨ht.1,ht'.le⟩) (by positivity)

theorem global_scaled_small (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) (small : ScaledSmallData ν S) :
    modeloNS.GlobalSmooth (ν,(S : E3 → E3)) := by
  by_contra hn
  obtain ⟨T,hT,hs,hblow⟩ := (EnstrophyBlowupCriterion_iff_classical modeloNS).mp ATK.NSCriterio.criterio (ν,(S : E3 → E3))
    ⟨hν,⟨S,rfl⟩,hdiv⟩ hn
  obtain ⟨B,hB⟩ := O3_scaled_small ν hν S hdiv small hs
  obtain ⟨t,ht,hlt⟩ := hblow B
  exact (not_lt_of_ge (hB t ht)) hlt

def O3BeyondScaledSmallPicard : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (S : SchwartzMap E3 E3), (∀ x, div S x = 0) →
    (S : E3 → E3) ≠ (fun _ => 0) → ¬ ScaledSmallData ν S →
    ∀ T : ℝ, T₀ (dadoNS ν hν S).c (dadoNS ν hν S).M₀ < T →
      modeloNS.SmoothOn (ν,(S : E3 → E3)) T →
      ∃ B, ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν,(S : E3 → E3)) t ≤ B

theorem O3_iff_beyond_scaled_small_picard :
    EnstrophyAPrioriBoundQ modeloNS ↔ O3BeyondScaledSmallPicard := by
  constructor
  · intro h ν hν S hdiv hz hs T ht hT
    exact (EnstrophyAPrioriBound_iff_real modeloNS).mp h _ ⟨hν,⟨S,rfl⟩,hdiv⟩ T ((T₀_pos (dadoNS ν hν S).hc _).trans ht) hT
  · intro h
    apply ATK.NSTerminalLocalDischarge.O3_iff_beyond_picard.mpr
    intro ν hν S hdiv hz T ht hT
    by_cases hs : ScaledSmallData ν S
    · exact O3_scaled_small ν hν S hdiv hs hT
    · exact h ν hν S hdiv hz hs T ht hT

theorem clayA_of_beyond_scaled_small_picard (h : O3BeyondScaledSmallPicard) :
    ClayStatementA modeloNS :=
  ns_conditional ATK.NSCriterio.criterio (O3_iff_beyond_scaled_small_picard.mpr h)
end ATK.NSScaledSmallDataO3
#print axioms ATK.NSScaledSmallDataO3.fourier_barrier_scaled
#print axioms ATK.NSScaledSmallDataO3.smallData_implies_scaled
#print axioms ATK.NSScaledSmallDataO3.scaled_iff_product
#print axioms ATK.NSScaledSmallDataO3.scaled_iff_initial_product
#print axioms ATK.NSScaledSmallDataO3.O3_scaled_small
#print axioms ATK.NSScaledSmallDataO3.global_scaled_small
#print axioms ATK.NSScaledSmallDataO3.O3_iff_beyond_scaled_small_picard
#print axioms ATK.NSScaledSmallDataO3.clayA_of_beyond_scaled_small_picard
