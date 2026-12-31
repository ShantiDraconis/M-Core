import ATK.NSEnstrZeroPersistence537

/-! Exact attained Fourier continuation gate from integral squared enstrophy.
No time-uniform pointwise enstrophy bound is assumed in the producer. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Real Set Filter Topology
open scoped ContDiff SchwartzMap
open ATK.Conditional.NavierStokes
open ATK.NSFisico ATK.NSCampos ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSCriterio
open ATK.LigacaoNS ATK.NSFourierBase ATK.NSEquacao ATK.NSRegular ATK.NSEnergia
  ATK.NSPicard ATK.NSContinua ATK.NSEnstrCubicWiener536 ATK.NSEnstrEnergyTail536
namespace ATK.NSEnstrIntegral541

theorem enstrophy_exponential_integral_bound {c T : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Q 1 (fun ξ => v (ξ,t)) ≤ Q 1 (fun ξ => v (ξ,0)) *
      exp (cubicK c * ∫ q in (0:ℝ)..t, (Q 1 (fun ξ => v (ξ,q)))^2) := by
  let x := fun q => Q 1 (fun ξ => v (ξ,q))
  let g := fun q => (x q)^2
  let X' := fun q => ∫ ξ, ‖ξ‖^(2*1)*(2*inner ℝ (v (ξ,q)) (dv c v (ξ,q)))
  let I := fun q => ∫ u in (0:ℝ)..q, g u
  let K := cubicK c
  let F := fun q => exp (-K*I q)*x q
  let F' := fun q => exp (-K*I q)*(X' q-K*(x q)^3)
  have hxc : ContinuousOn x (Icc 0 T) := continuousOn_Q h 1
  have hgc : ContinuousOn g (Icc 0 T) := hxc.pow 2
  have hIc : ContinuousOn I (Icc 0 T) := by
    have hh := intervalIntegral.continuousOn_primitive_interval (μ:=volume) (a:=0) (b:=T)
      (f:=g) (by rw [uIcc_of_le h.pos.le]; exact hgc.integrableOn_Icc)
    rwa [uIcc_of_le h.pos.le] at hh
  have hFc : ContinuousOn F (Icc 0 T) :=
    ((continuousOn_const.mul hIc).rexp).mul hxc
  have hd : ∀ u∈interior (Icc 0 T), HasDerivWithinAt F (F' u) (interior (Icc 0 T)) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hnhds : Icc 0 T ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    have hi : HasDerivAt I (g u) u := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hgc.continuousAt hnhds)
      · refine (hgc.mono ?_).intervalIntegrable
        rw [uIcc_of_le hu.1.le]
        exact Icc_subset_Icc le_rfl hu.2.le
      · exact (hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    have hx := (hasDerivWithinAt_Q h 1 (Ioo_subset_Icc_self hu)).hasDerivAt hnhds
    have hprod := ((hi.const_mul (-K)).exp.mul hx).hasDerivWithinAt (s:=interior (Icc 0 T))
    convert hprod using 1 <;> (try rfl) <;> (try dsimp [F,F',g,x,X']) <;> ring
  have hn (q:ℝ) (hq : q∈interior (Icc 0 T)) : F' q≤0 := by
    have hc := native_enstrophy_derivative_cubic h (interior_subset hq)
    change X' q≤K*(x q)^3 at hc
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hc)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hFc hd hn
  have he := hanti (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,h.pos.le⟩) ht ht.1
  change exp (-K*I t)*x t≤exp (-K*I 0)*x 0 at he
  have hz : I 0=0 := by simp [I]
  rw [hz,mul_zero,exp_zero,one_mul,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at he
  simpa [x,I,g,K,mul_comm] using he

/-- The genuine cumulative enstrophy-squared budget yields a uniform
pointwise estimate for all attained slices with an explicit exact constant. -/
theorem enstrophy_bound_of_integral_budget {c T M : ℝ} {v : E3 × ℝ → C3}
    (h : SolF c T v)
    (hM : ∀ t∈Icc 0 T, (∫ q in (0:ℝ)..t, (Q 1 (fun ξ => v (ξ,q)))^2) ≤ M) :
    ∀ t∈Icc 0 T, Q 1 (fun ξ => v (ξ,t)) ≤
      Q 1 (fun ξ => v (ξ,0))*exp (cubicK c*M) := by
  intro t ht
  apply (enstrophy_exponential_integral_bound h ht).trans
  apply mul_le_mul_of_nonneg_left _ (Q_nonneg _ _)
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_left (hM t ht) (cubicK_pos h.hc).le

/-- Reproduce the original native continuation consumer with the
cumulative budget instead of a pointwise uniform enstrophy premise. -/
theorem continuity_from_integral_budget {D : Dado} {T M : ℝ} (hT : 0<T)
    {v : E3 × ℝ → C3} (hv : Sol D T v)
    (hw : ∀ m, ∃ A, Cota m A D.v₀)
    (hd : ∀ p : E3 × ℝ, ip p.1 (v p)=0)
    (hh : ∀ ξ t, v (-ξ,t)=cj (v (ξ,t)))
    (hM : ∀ t∈Icc 0 T, (∫ q in (0:ℝ)..t, (Q 1 (fun ξ => v (ξ,q)))^2) ≤ M)
    {T' : ℝ} (hT' : T≤T') :
    ∀ t∈Icc 0 T, Cota 4 (Bnd D.c D.M₀ (Q 0 D.v₀)
      (Q 1 D.v₀*exp (cubicK D.c*M)) T') (fun ξ => v (ξ,t)) := by
  have h := solF_of_sol_gen hT hv hw hd hh
  have hE := enstrophy_bound_of_integral_budget h hM
  have hinit : (fun ξ => v (ξ,0))=D.v₀ := funext fun ξ => sol_zero hT.le hv ξ
  rw [hinit] at hE
  exact cota_continua hT hv hw hd hh hE hT'

/-- Actual classical consumer: one uniform cumulative budget for this
datum over all attained Fourier prefixes suffices for its O3 bound. -/
theorem O3_from_integral_budget (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, ATK.LigacaoNS.div S x=0) {M : ℝ}
    (hM : ∀ T>0, ∀ v : E3 × ℝ → C3, Sol (dadoNS ν hν S) T v →
      (∀ p : E3 × ℝ, ip p.1 (v p)=0) →
      (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) →
      ∀ t∈Icc 0 T, (∫ q in (0:ℝ)..t, (Q 1 (fun ξ => v (ξ,q)))^2) ≤ M) :
    ∃ B, ∀ T, modeloNS.SmoothOn (ν,(S:E3 → E3)) T →
      ∀ t∈Ico 0 T, modeloNS.enstrophy (ν,(S:E3 → E3)) t ≤ B := by
  let c := 4*π^2*ν
  let B := 4*π^2*(Q 1 (v0S S)*exp (cubicK c*M))
  refine ⟨B,fun T hT t ht => ?_⟩
  obtain ⟨U,P,hU⟩ := hT
  obtain ⟨Tw,hTw,w,hw,hwd,hwh⟩ :=
    ATK.NSClassicalConsumers.fourier_ext_before hν S hdiv hU ht
  have hTwpos := ht.1.trans_lt hTw
  have hwF := solF_of_sol hν hTwpos hw hwd hwh
  have hwL := solucaoLocal_de_sol hν hTwpos hw hwd hwh
  have hB := enstrophy_bound_of_integral_budget hwF (hM Tw hTwpos w hw hwd hwh)
    t ⟨ht.1,hTw.le⟩
  have hinit : (fun ξ => w (ξ,0))=(v0S S:E3 → C3) :=
    funext fun ξ => sol_zero hTwpos.le hw ξ
  rw [hinit] at hB
  obtain ⟨Rw,hRw⟩ := hw.cota
  have hBW : ∀ x, ∀ s∈Icc 0 t, ‖Ufis w (x,s)‖ ≤ Rw*Kp 4 :=
    fun x s _ => norm_Ufis_le hw hwF hRw x s
  rw [ATK.NSTerminalLocalDischarge.model_enstrophy_eq hν hwL ⟨ht.1,hTw⟩ hBW,
    enstrofia_eq_Q hwF ⟨ht.1,hTw.le⟩]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

/-- Exact original O3 type: a universal independent supplier of the
cumulative budgets would suffice. This theorem does not assume O3. -/
def IntegralBudgetSupplier : Prop :=
    ∀ (ν : ℝ) (hν : 0<ν) (S : SchwartzMap E3 E3),
      (∀ x, ATK.LigacaoNS.div S x=0) →
      ∃ M : ℝ, ∀ T>0, ∀ v : E3 × ℝ → C3, Sol (dadoNS ν hν S) T v →
        (∀ p : E3 × ℝ, ip p.1 (v p)=0) →
        (∀ ξ t, v (-ξ,t)=cj (v (ξ,t))) →
        ∀ t∈Icc 0 T, (∫ q in (0:ℝ)..t, (Q 1 (fun ξ => v (ξ,q)))^2) ≤ M

theorem O3_of_universal_integral_budget (supplier : IntegralBudgetSupplier) :
    EnstrophyAPrioriBound modeloNS := by
  apply (EnstrophyAPrioriBound_iff_real modeloNS).mpr
  intro u hu T hT hS
  rcases u with ⟨ν,u⟩
  rcases hu with ⟨hν,⟨S,rfl⟩,hdiv⟩
  obtain ⟨M,hM⟩ := supplier ν hν S hdiv
  obtain ⟨B,hB⟩ := O3_from_integral_budget ν hν S hdiv hM
  exact ⟨B,hB T hS⟩

/-- The actual classical consumer is replayed; no terminal claim until
IntegralBudgetSupplier has a legitimate universal proof. -/
theorem clay_NS_from_integral_budget (supplier : IntegralBudgetSupplier) :
    ClayStatementA modeloNS :=
  ns_conditional ATK.NSCriterio.criterio (O3_of_universal_integral_budget supplier)

#print axioms enstrophy_exponential_integral_bound
#print axioms enstrophy_bound_of_integral_budget
#print axioms continuity_from_integral_budget
#print axioms O3_from_integral_budget
#print axioms O3_of_universal_integral_budget
#print axioms clay_NS_from_integral_budget
end ATK.NSEnstrIntegral541
