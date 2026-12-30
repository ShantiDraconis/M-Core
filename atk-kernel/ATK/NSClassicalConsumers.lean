import ATK.NSReducao
import ATK.NSCriterio

open MeasureTheory Set Real
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS ATK.NSReducao
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia (Q)
namespace ATK.NSClassicalConsumers

/-- The physical enstrophy bound on the whole maximal Fourier interval
contradicts finite maximality. This uses only the proved analytic continuation
and weak–strong uniqueness components, not the final B3 theorem. -/
theorem maximal_excluded {ν : ℝ} (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) {T : ℝ} {U : E3 × ℝ → E3} {P : E3 × ℝ → ℝ}
    (hU : SolucaoLocal ν S T U P)
    (hb : BddAbove (Tempos (dadoNS ν hν S)))
    (hTsT : sSup (Tempos (dadoNS ν hν S)) ≤ T)
    (B : ℝ) (hB : ∀ t ∈ Ico 0 (sSup (Tempos (dadoNS ν hν S))),
      ∫ x, gradSq (fatia U t) x ≤ B) : False := by
  set D := dadoNS ν hν S with hD_def
  have hD : DadoSim D := ⟨ip_v0 S hdiv, herm_v0 S⟩
  have hw : ∀ m, ∃ M, Cota m M D.v₀ := fun m => cota_v0 S m
  set Ts := sSup (Tempos D) with hTs_def
  have hTs : 0 < Ts := Tstar_pos hb hD
  have h : ∀ t ∈ Ico 0 Ts, Ext D t := fun t ht => ext_of_lt hD ht.1 ht.2
  set V := glue D (Ico 0 Ts) h with hV_def
  have hV : Compat D Ts V :=
    compat_glue D h Ico_subset_Ici_self fun T _ hT s hs => ⟨hs.1, hs.2.trans_lt hT⟩
  obtain ⟨hS, -, hBW⟩ := solucaoLocal_compat hν S hTs hV
  have hBe : ∀ t ∈ Ico 0 Ts, ∫ x, gradSq (fatia (Ufis V) t) x ≤ B := by
    intro t ht
    obtain ⟨C,hC⟩ := hBW t ht
    have hu := ATK.NSUnico.unicidade hU hS hν ht.1 (ht.2.trans_le hTsT) ht.2 hC
    have ef : fatia U t = fatia (Ufis V) t := funext fun x => hu x t ⟨ht.1,le_rfl⟩
    rw [← ef]
    exact hB t ht
  set E := B / (4 * π ^ 2) with hE_def
  have hQ : ∀ T, 0 ≤ T → T < Ts → ∀ v, Sol D T v → (∀ p : E3 × ℝ, ip p.1 (v p) = 0) →
      (∀ ξ t, v (-ξ, t) = cj (v (ξ, t))) → ∀ t ∈ Icc 0 T, Q 1 (fun ξ => v (ξ, t)) ≤ E := by
    intro T hT0 hT v hv hd hh t ht
    obtain ⟨v', hv', -, -, he⟩ := hV T hT0 hT
    have hu := sol_unique hv hv' ht.1 ht.2 ht.2
    have htT : t ∈ Ico 0 Ts := ⟨ht.1, ht.2.trans_lt hT⟩
    have hx : fatia (Ufis V) t = fatia (Ufis v) t := funext fun x =>
      Ufis_congr (fun ξ => (he ξ t ht).trans (hu ξ t ⟨ht.1, le_rfl⟩).symm) x
    rcases eq_or_lt_of_le hT0 with hT0' | hTpos
    · subst hT0'
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      have := hBe 0 htT
      rw [hx] at this
      obtain ⟨v₁, hv₁, hd₁, hh₁, he₁⟩ := hV (Ts / 2) (by positivity) (by linarith)
      have hF₁ := solF_of_sol hν (by positivity) hv₁ hd₁ hh₁
      have hx₁ : fatia (Ufis v) 0 = fatia (Ufis v₁) 0 := funext fun x =>
        Ufis_congr (fun ξ => (hu ξ 0 ⟨le_rfl, le_rfl⟩).trans
          ((he ξ 0 ⟨le_rfl, le_rfl⟩).symm.trans (he₁ ξ 0 ⟨le_rfl, by positivity⟩))) x
      rw [hx₁, enstrofia_eq_Q hF₁ ⟨le_rfl, by positivity⟩] at this
      have hv0 : (fun ξ => v (ξ, 0)) = fun ξ => v₁ (ξ, 0) := funext fun ξ =>
        (hu ξ 0 ⟨le_rfl, le_rfl⟩).trans ((he ξ 0 ⟨le_rfl, le_rfl⟩).symm.trans
          (he₁ ξ 0 ⟨le_rfl, by positivity⟩))
      rw [hv0, hE_def, le_div_iff₀ (by positivity)]
      linarith
    · have hF := solF_of_sol hν hTpos hv hd hh
      have := hBe t htT
      rw [hx, enstrofia_eq_Q hF ht] at this
      rw [hE_def, le_div_iff₀ (by positivity)]
      linarith
  refine explosao_peso4 hb hD (M := max D.M₀ (Bnd D.c D.M₀ (Q 0 D.v₀) E Ts)) ?_
  intro T hT0 hT v hv hd hh
  rcases eq_or_lt_of_le hT0 with hT0' | hTpos
  · subst hT0'
    have h0 : (fun ξ => v (ξ, 0)) = D.v₀ := funext fun ξ => sol_zero le_rfl hv ξ
    rw [h0]
    exact D.cota.mono (le_max_left _ _)
  · have := cota_continua hTpos hv hw hd hh (hQ T hT0 hT v hv hd hh) hT.le T ⟨hT0, le_rfl⟩
    exact this.mono (le_max_right _ _)

/-- Every point strictly within ANY physical local solution lies strictly
before some Fourier extension. -/
theorem fourier_ext_before {ν : ℝ} (hν : 0 < ν) (S : SchwartzMap E3 E3)
    (hdiv : ∀ x, div S x = 0) {T : ℝ} {U : E3 × ℝ → E3} {P : E3 × ℝ → ℝ}
    (hU : SolucaoLocal ν S T U P) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ T', t < T' ∧ Ext (dadoNS ν hν S) T' := by
  let D := dadoNS ν hν S
  have hD : DadoSim D := ⟨ip_v0 S hdiv,herm_v0 S⟩
  by_cases hb : BddAbove (Tempos D)
  · let Ts := sSup (Tempos D)
    have hTs : 0 < Ts := Tstar_pos hb hD
    have htTs : t < Ts := by
      by_contra hnt
      have hst : Ts ≤ t := le_of_not_gt hnt
      have hstT : Ts < T := hst.trans_lt ht.2
      obtain ⟨C,hC⟩ := hU.2.2.2.2.2 Ts hstT
      exact maximal_excluded hν S hdiv hU hb hstT.le C fun s hs =>
        (hC s ⟨hs.1,hs.2.le⟩).2.2
    obtain ⟨T',ht',hT'⟩ := exists_between htTs
    exact ⟨T',ht',ext_of_lt hD (ht.1.trans ht'.le) hT'⟩
  · exact ⟨t+1,lt_add_one _,ext_of_not_bdd hb (by linarith [ht.1])⟩

theorem existenciaLocal : ExistenciaLocal :=
  ATK.NSLocal.smoothOn_local

/-- Exact row1966 consumer premise. The comparison solution is taken from
the constructed Fourier extension, not assumed for either arbitrary solution. -/
theorem unicidade : Unicidade := by
  rintro ⟨ν,u⟩ ⟨hν,⟨S,hS⟩,hdiv⟩ T₁ T₂ U₁ U₂ P₁ P₂ h₁ h₂ x t ht ht₁ ht₂
  simp only at hν hS hdiv
  subst hS
  obtain ⟨T',ht',v,hv,hd,hh⟩ := fourier_ext_before hν S hdiv h₁ ⟨ht,ht₁⟩
  have hT' : 0 < T' := ht.trans_lt ht'
  have hF := solF_of_sol hν hT' hv hd hh
  have hL := solucaoLocal_de_sol hν hT' hv hd hh
  obtain ⟨R,hR⟩ := hv.cota
  have hb : ∀ x, ∀ s ∈ Icc 0 t, ‖Ufis v (x,s)‖ ≤ R * Kp 4 :=
    fun x s _ => norm_Ufis_le hv hF hR x s
  have e₁ := ATK.NSUnico.unicidade h₁ hL hν ht ht₁ ht' hb x t ⟨ht,le_rfl⟩
  have e₂ := ATK.NSUnico.unicidade h₂ hL hν ht ht₂ ht' hb x t ⟨ht,le_rfl⟩
  exact e₁.trans e₂.symm

/-- Exact row1967: a solution with uniform enstrophy on [0,T) has a genuine
local extension beyond T. -/
theorem continuacao : Continuacao := by
  rintro ⟨ν,u⟩ ⟨hν,⟨S,hS⟩,hdiv⟩ T U P hT hU ⟨B,hB⟩
  simp only at hν hS hdiv
  subst hS
  let D := dadoNS ν hν S
  have hD : DadoSim D := ⟨ip_v0 S hdiv,herm_v0 S⟩
  have hx : ∃ T', T < T' ∧ Ext D T' := by
    by_cases hb : BddAbove (Tempos D)
    · let Ts := sSup (Tempos D)
      have htTs : T < Ts := by
        by_contra hnt
        have hs : Ts ≤ T := le_of_not_gt hnt
        exact maximal_excluded hν S hdiv hU hb hs B fun s hs' =>
          hB s ⟨hs'.1,hs'.2.trans_le hs⟩
      obtain ⟨T',ht',hT'⟩ := exists_between htTs
      exact ⟨T',ht',ext_of_lt hD (hT.le.trans ht'.le) hT'⟩
    · exact ⟨T+1,lt_add_one _,ext_of_not_bdd hb (by linarith)⟩
  obtain ⟨T',ht',v,hv,hd,hh⟩ := hx
  exact ⟨T',ht',_,_,solucaoLocal_de_sol hν (hT.trans ht') hv hd hh⟩

/-- Exact row1968: energy inequality for every local solution of the original
physical model. -/
theorem desigualdadeEnergia : DesigualdadeEnergia := by
  rintro ⟨ν,u⟩ ⟨hν,⟨S,hS⟩,hdiv⟩ T U P hU t ht
  simp only at hν hS hdiv
  subst hS
  obtain ⟨T',ht',v,hv,hd,hh⟩ := fourier_ext_before hν S hdiv hU ht
  have hT' := ht.1.trans_lt ht'
  have hF := solF_of_sol hν hT' hv hd hh
  have hL := solucaoLocal_de_sol hν hT' hv hd hh
  have hf : ∀ x, U (x,t) = Ufis v (x,t) :=
    fun x => unicidade (ν,(S : E3 → E3)) ⟨hν,⟨S,rfl⟩,hdiv⟩
      T T' U (Ufis v) P (Pfis v) hU hL x t ht.1 ht.2 ht'
  have htc : t ∈ Icc 0 T' := ⟨ht.1,ht'.le⟩
  have hz : (fun x => Ufis v (x,0)) = fun x => S x := funext hL.2.2.1
  simp only [hf]
  have e0 : (∫ x, ‖S x‖ ^ 2) = ∫ x, ‖Ufis v (x,0)‖ ^ 2 := by
    congr 1
    funext x
    rw [hL.2.2.1 x]
  rw [(energia_Ufis hF htc).2, e0, (energia_Ufis hF ⟨le_rfl,hT'.le⟩).2]
  simpa [Q] using energia_decresce hF htc

theorem b3_exact_four_producers :
    ATK.Conditional.NavierStokes.EnstrophyBlowupCriterionQ modeloNS :=
  (ATK.Conditional.NavierStokes.EnstrophyBlowupCriterion_iff_classical _).mpr
    (b3_de_classicos existenciaLocal unicidade continuacao desigualdadeEnergia)

end ATK.NSClassicalConsumers
#print axioms ATK.NSClassicalConsumers.maximal_excluded
#print axioms ATK.NSClassicalConsumers.fourier_ext_before
#print axioms ATK.NSClassicalConsumers.existenciaLocal
#print axioms ATK.NSClassicalConsumers.unicidade
#print axioms ATK.NSClassicalConsumers.continuacao
#print axioms ATK.NSClassicalConsumers.desigualdadeEnergia
#print axioms ATK.NSClassicalConsumers.b3_exact_four_producers
