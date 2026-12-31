import ATK.Reformulacoes
import ATK.ProducerAnalytic
import ATK.ZeroClasses.LagariasHadamard
import ATK.ZeroClasses.LiCompleto
import ATK.ZeroClasses.LiouvilleRH
import ATK.DescargaCondicionais
import ATK.HurwitzJensen
import Main

/-!
External RH transports. The root witness comes from grh-lean, not a new ATK
proof. Each consumer uses a theorem with the exact type of its parameter.
The independent research route remains open. New wrappers require kernel
revalidation on the pinned Mathlib/GRH environment.
-/
open ATK.Conditional.Riemann ATK.BaseRiemannXi Filter Topology

namespace ATK.RecoveredExternalRHConsequences

theorem lagarias_input :
    ∀ s : ℂ, 1 / 2 < s.re → riemannXi s ≠ 0 →
      0 ≤ ATK.ZeroClasses.Lagarias.Lg s :=
  ATK.ZeroClasses.LagariasHadamard.positividade_iff_RH.mpr _root_.riemannHypothesis

theorem li_input :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ ATK.ZeroClasses.LiCompleto.lam n :=
  ATK.ZeroClasses.LiCompleto.rh_iff_li.mp _root_.riemannHypothesis

theorem residual_input :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∃ c : Fin N → ℝ, residualSq N c < e :=
  ATK.Reformulacoes.rh_iff_residuo.mp _root_.riemannHypothesis

theorem lagarias_consumer : RiemannHypothesis :=
  ATK.ZeroClasses.Lagarias.positividade_implica_RH lagarias_input

theorem li_consumer : RiemannHypothesis :=
  ATK.ZeroClasses.LiCompleto.RH_of_lam_nonneg li_input

theorem residual_consumer : RiemannHypothesis :=
  ATK.ProducerAnalytic.rh_of_arbitrarily_small_residual residual_input

#print axioms lagarias_input
#print axioms li_input
#print axioms residual_input
#print axioms lagarias_consumer
#print axioms li_consumer
#print axioms residual_consumer

/-! Four additional exact consumer premises. External inheritance only. -/
open Set Complex

theorem monotonia_input :
    ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖riemannXi (σ + t * I)‖) (Ioi (1 / 2)) :=
  ATK.ZeroClasses.LagariasHadamard.monotonia_iff_RH.mpr _root_.riemannHypothesis

theorem zr_empty_input : ∀ s ∈ ATK.ZeroClasses.Regions.ZR, False :=
  Set.eq_empty_iff_forall_notMem.mp
    (ATK.ZeroClasses.Regions.ZL_vazio_iff_ZR.mp
      (ATK.ZeroClasses.Regions.rh_iff_ZL.mp _root_.riemannHypothesis))

theorem liouville_le_input :
    ∀ ε : ℝ, 0 < ε → ∃ A K : ℝ, ∀ N : ℕ,
      ATK.ZeroClasses.LiouvilleRH.Lv N ≤ A * ((N : ℝ) + 1) ^ (1 / 2 + ε) + K :=
  ATK.ZeroClasses.LiouvilleRH.rh_iff_liouville_le.mp _root_.riemannHypothesis

theorem liouville_ge_input :
    ∀ ε : ℝ, 0 < ε → ∃ A K : ℝ, ∀ N : ℕ,
      -(A * ((N : ℝ) + 1) ^ (1 / 2 + ε)) - K ≤ ATK.ZeroClasses.LiouvilleRH.Lv N :=
  ATK.ZeroClasses.LiouvilleRH.rh_iff_liouville_ge.mp _root_.riemannHypothesis

theorem monotonia_consumer : RiemannHypothesis :=
  ATK.ZeroClasses.Lagarias.monotonia_implica_RH monotonia_input

theorem zr_empty_consumer : RiemannHypothesis :=
  ATK.ZeroClasses.Lagarias.rh_de_ZR_vazio zr_empty_input

theorem liouville_le_consumer : RiemannHypothesis :=
  ATK.ZeroClasses.LiouvilleRH.rh_of_liouville_le liouville_le_input

theorem liouville_ge_consumer : RiemannHypothesis :=
  ATK.ZeroClasses.LiouvilleRH.rh_of_liouville_ge liouville_ge_input

#print axioms monotonia_input
#print axioms zr_empty_input
#print axioms liouville_le_input
#print axioms liouville_ge_input
#print axioms monotonia_consumer
#print axioms zr_empty_consumer
#print axioms liouville_le_consumer
#print axioms liouville_ge_consumer

/-! Four more historical producer-to-consumer links. These inherit RH from
    the attributed external theorem; they are not independent RH proofs. -/
theorem entradas_input : ATK.NecessidadeBD.EntradasNecessidade :=
  ATK.ZeroClasses.LittlewoodMu.entradas _root_.riemannHypothesis

theorem dinf_input : ATK.DInfinito.dInf = 0 :=
  ATK.DescargaCondicionais.rh_iff_dInf_eq_zero.mp _root_.riemannHypothesis

theorem rota_input : ATK.FechamentoO1.RotaO1 :=
  ATK.FechamentoO1.rotaO1_iff_rh.mpr _root_.riemannHypothesis

theorem jensen0_input :
    ∀ d, ATK.Laguerre.RealRooted
      (ATK.JensenPolya.jensen ATK.JensenPolya.γXi d 0) :=
  ATK.Hurwitz.rh_iff_jensen0.mp _root_.riemannHypothesis

theorem entradas_consumer : Tendsto DN atTop (𝓝 0) :=
  ATK.NecessidadeBD.DN_tendsto_zero_of_entradas entradas_input

theorem dinf_consumer : RiemannHypothesis :=
  ATK.DInfinito.rh_of_dInf_eq_zero dinf_input

theorem rota_consumer : RiemannHypothesis :=
  ATK.FechamentoO1.fecha_O1 rota_input

theorem jensen0_consumer : RiemannHypothesis :=
  ATK.Hurwitz.rh_de_jensen jensen0_input

#print axioms entradas_input
#print axioms dinf_input
#print axioms rota_input
#print axioms jensen0_input
#print axioms entradas_consumer
#print axioms dinf_consumer
#print axioms rota_consumer
#print axioms jensen0_consumer

end ATK.RecoveredExternalRHConsequences
