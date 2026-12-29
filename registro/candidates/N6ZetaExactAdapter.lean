/-!
CANDIDATE SOURCE FOR THE OFFICIAL 4.35 / Mathlib 56a0058 REPLAY ONLY.
The independent producer modules have local 4.19 kernel logs. This adapter
has not been elaborated against the official project pin. No ledger debit.
-/
import ATK.N6CanonicalTransportAssembly
import ATK.N6Montagem
import ATK.ZeroClasses.Hadamard

open Complex Filter Topology Metric Polynomial
open scoped BigOperators
namespace ATK.N6ZetaExactAdapter

open ATK.ZetaSimetria ATK.ZeroClasses.Canonico
open ATK.ZeroClasses.CanonicoInteira ATK.ZeroClasses.JensenLocal

theorem zeta_conjugate_order {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    analyticOrderNatAt riemannZeta z = analyticOrderNatAt riemannZeta ((starRingEnd ℂ) z) := by
  have hz1 : z ≠ 1 := by rintro rfl; simp at h1
  have hz'0 : 0 < ((starRingEnd ℂ) z).re := by simpa using h0
  have hz'1 : (starRingEnd ℂ) z ≠ 1 := by
    intro h
    have h' : z = 1 := by simpa using congrArg (starRingEnd ℂ) h
    exact hz1 h'
  have hza := analyticOn_riemannZeta z (Set.mem_compl_singleton_iff.mpr hz1)
  have hz'a := analyticOn_riemannZeta ((starRingEnd ℂ) z) (Set.mem_compl_singleton_iff.mpr hz'1)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ordem_zeta_finita h0 hz1)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ordem_zeta_finita hz'0 hz'1)
  obtain ⟨a, ha, ha0, hfa⟩ := hza.analyticOrderAt_eq_natCast.mp hm.symm
  obtain ⟨b, hb, hb0, hfb⟩ := hz'a.analyticOrderAt_eq_natCast.mp hn.symm
  have he : m = n :=
    ATK.N6ConjugateMultiplicity.conjugate_finite_exponents
      (fun w => riemannZeta_conj w) ha.continuousAt ha0 hb.continuousAt hb0
      (by simpa only [smul_eq_mul] using hfa) (by simpa only [smul_eq_mul] using hfb)
  unfold analyticOrderNatAt
  rw [← hm, ← hn, he]

theorem zeta_torcao_order (z : Z) :
    analyticOrderNatAt riemannZeta (z : ℂ) =
      analyticOrderNatAt riemannZeta (1-(starRingEnd ℂ) (z : ℂ)) := by
  have h0 : 0 < ((starRingEnd ℂ) (z : ℂ)).re := by simpa using z.property.2.1
  have h1 : ((starRingEnd ℂ) (z : ℂ)).re < 1 := by simpa using z.property.2.2
  exact (zeta_conjugate_order z.property.2.1 z.property.2.2).trans
    (ordemNat_zeta_reflexao h0 h1).symm

/-- This is the exact previously missing input of N6Montagem.
No statement about the zeros of H0 being real is assumed. -/
theorem actual_approximants :
    ∃ (p : ℕ → ℝ[X]) (c : ℂ), c ≠ 0 ∧
      (∀ N, p N ≠ 0) ∧
      (∀ N r, r ∈ ((p N).map (algebraMap ℝ ℂ)).roots → r.im^2 ≤ (1/4 : ℝ)) ∧
      (∀ z₀ R, TendstoUniformlyOn (fun N z => ((p N).map (algebraMap ℝ ℂ)).eval z)
        (fun z => c * ATK.DBN.H 0 z) atTop (closedBall z₀ R)) := by
  classical
  let m : Z → ℕ := fun z => analyticOrderNatAt riemannZeta (z : ℂ)
  let ρ : ZM → ℂ := fun q => q.1
  let S : ℕ → Finset Z := fun n =>
    ((ATK.FechamentoO1.zerosSim_finito (n : ℝ)).toFinset.subtype (· ∈ Z))
  have hS : ∀ n z, z ∈ S n ↔ |(z : ℂ).im| ≤ (n : ℝ) := by
    intro n z
    simp only [S, Finset.mem_subtype, Set.Finite.mem_toFinset, ATK.FechamentoO1.zerosSim]
    exact ⟨fun h => h.2, fun h => ⟨z.property,h⟩⟩
  have hcof : Tendsto (fun n => (S n).sigma (fun z => (Finset.univ : Finset (Fin (m z))))) atTop atTop := by
    change Tendsto (fun n : ℕ => simT (n : ℝ)) atTop atTop
    exact simT_tendsto.comp tendsto_natCast_atTop_atTop
  have hsum : Summable (fun q : ZM => ‖ρ q‖⁻¹ ^ 2) := by
    simpa [ρ, one_div, inv_pow] using summable_ZM
  let P : C(ℂ, ℂ) := ⟨Pcan, Pcan_differentiable.continuous⟩
  have hcan : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun (s : Finset ZM) w =>
        ∏ q ∈ s, ATK.N6CenteredProduct.genusOne (w/ρ q)) P atTop (closedBall 0 R) := by
    intro R hR
    exact prodE_tendstoUniformlyOn (r := ρ) ZM_ne_zero summable_ZM hR
  obtain ⟨A,B,hAB⟩ := ATK.ZeroClasses.Hadamard.xi_hadamard
  let F : C(ℂ, ℂ) := ⟨ATK.XiTP.gXi, ATK.XiTP.gXi_differentiable.continuous⟩
  have hF : ∀ z, F z = cexp (A+B*(1/2+I*z)) * P (1/2+I*z) := by
    intro z
    change riemannXi (1/2+z*I) = _
    rw [mul_comm z I]
    exact hAB _
  have hF₀ : F 0 ≠ 0 := by
    intro h
    apply ATK.DBNF.H_ne_zero_at_zero 0
    rw [ATK.DBN.H_zero]
    change F 0 / 2 = 0
    rw [h, zero_div]
  obtain ⟨p,hp,hr,hlim⟩ := ATK.N6MultiplicityActions.centered_canonical_witness
    Z m (fun z => z.property.2)
    (fun z hz => ATK.ZetaSimetria.im_ne_zero_of_mem_Z z.property (by rw [hz]; norm_num))
    (fun _ h => tensao_mem_Z h) (fun _ h => torcao_mem_Z h)
    (fun z => (ordemNat_zeta_reflexao z.property.2.1 z.property.2.2).symm)
    zeta_torcao_order S (fun n => (n : ℝ)) hS hcof hsum P hcan A B F hF hF₀ ATK.XiTP.gXi_neg
  refine ⟨p, 2/(F 0), div_ne_zero two_ne_zero hF₀, hp, hr, ?_⟩
  intro z₀ R
  apply (hlim z₀ R).congr_right
  intro z hz
  rw [ATK.DBN.H_zero]
  change (F 0)⁻¹ * F z = 2/(F 0) * (F z/2)
  ring

/-- Exact target of the N6 nonemptiness row, if replay succeeds. -/
theorem S_nonempty : ATK.DBN.S.Nonempty := by
  obtain ⟨p,c,hc,hp,hr,hlim⟩ := actual_approximants
  exact ⟨1/8, ATK.N6Montagem.S_nonempty_de_aproximantes p c hc hp hr hlim⟩

/-- Replay the historical consumer with N6 supplied; the remaining genuine
hypotheses are deliberately not disguised as a proof of RH. -/
theorem original_consumer (hb : BddBelow ATK.DBN.S)
    (hup : ∀ s ∈ ATK.DBN.S, ∀ t, s ≤ t → t ∈ ATK.DBN.S)
    (hΛ : ATK.DBN.Lambda ≤ 0) : RiemannHypothesis :=
  ATK.DBN.rh_of_Lambda_le_zero S_nonempty hb ATK.DBNF.isClosed_S hup hΛ

end ATK.N6ZetaExactAdapter
#print axioms ATK.N6ZetaExactAdapter.zeta_conjugate_order
#print axioms ATK.N6ZetaExactAdapter.zeta_torcao_order
#print axioms ATK.N6ZetaExactAdapter.actual_approximants
#print axioms ATK.N6ZetaExactAdapter.S_nonempty
#print axioms ATK.N6ZetaExactAdapter.original_consumer
