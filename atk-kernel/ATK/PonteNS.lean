/-
ATK — Navier–Stokes: pontes sobre o modelo genuíno `ATK.LigacaoNS.modeloNS`.

Já no kernel: B3 (`ATK.NSCriterio.criterio`) e unicidade fraca–forte (`ATK.NSUnico.unicidade`).

Única HIPÓTESE nomeada, `EnstrofiaGlobal`: toda solução global suave de energia limitada tem
enstrofia finita em cada intervalo (fonte: T. Tao, arXiv:1108.1165, Corolário 11.1, com a
reescala ν → 1 e Fatou para passar de quase todo `t` a todo `t`; passos não formalizados).

* `limitada_de_global`: dela segue que a solução global é limitada em cada `ℝ³ × [0, τ]`
  (a cauda da prova repete o argumento de maximalidade de `NSCriterio.criterio`);
* `produtorO3_iff`: o produtor O3 é EQUIVALENTE ao enunciado (A) do Clay;
* `refuta`: um certificado de explosão refuta (A).

Nada aqui prova nem refuta Navier–Stokes.
-/
import ATK.NSCriterio

set_option autoImplicit false

open MeasureTheory Real Set Filter Topology
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS (E3 dX e div lap conv grad gradSq fatia NSEq SolucaoLocal SolucaoGlobal
  EnergiaAte Admissivel modeloNS)
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos ATK.NSEquacao
  ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSContinua ATK.NSCriterio
open ATK.NSEnergia (Q Q_nonneg)
open ATK.Conditional.NavierStokes

namespace ATK.PonteNS

/-- Toda solução global de energia limitada tem enstrofia finita em cada intervalo. -/
def EnstrofiaGlobal : Prop :=
  ∀ (ν : ℝ) (u₀ : E3 → E3) (U : E3 × ℝ → E3) (P : E3 × ℝ → ℝ), Admissivel (ν, u₀) →
    SolucaoGlobal ν u₀ U P → ∀ T, SolucaoLocal ν u₀ T U P

/-- Toda solução global é limitada em cada `ℝ³ × [0, τ]`. -/
theorem limitada_de_global (hE : EnstrofiaGlobal) (ν : ℝ) (u₀ : E3 → E3) (U : E3 × ℝ → E3)
    (P : E3 × ℝ → ℝ) (hd : Admissivel (ν, u₀)) (hG : SolucaoGlobal ν u₀ U P) (τ : ℝ) :
    ∃ B, ∀ x, ∀ s ∈ Icc 0 τ, ‖U (x, s)‖ ≤ B := by
  have hL := hE ν u₀ U P hd hG
  obtain ⟨hν, ⟨S, hS⟩, hdiv⟩ := hd
  simp only at hν hS hdiv
  subst hS
  set D := dadoNS ν hν S with hD_def
  have hD : DadoSim D := ⟨ip_v0 S hdiv, herm_v0 S⟩
  have hw : ∀ m, ∃ M, Cota m M D.v₀ := fun m => cota_v0 S m
  -- `U` coincide com toda família compatível de soluções de Fourier
  have key : ∀ Ts, 0 < Ts → ∀ V, Compat D Ts V → ∀ t ∈ Ico 0 Ts,
      (∃ B, ∀ x, ∀ s ∈ Icc 0 t, ‖U (x, s)‖ ≤ B) ∧ fatia U t = fatia (Ufis V) t := by
    intro Ts hTs V hV t ht
    obtain ⟨hSV, -, hB⟩ := solucaoLocal_compat hν S hTs hV
    obtain ⟨B, hB'⟩ := hB t ht
    have hu := ATK.NSUnico.unicidade (hL (t + 1)) hSV hν ht.1 (lt_add_one t) ht.2 hB'
    refine ⟨⟨B, fun x s hs => ?_⟩, funext fun x => hu x t ⟨ht.1, le_rfl⟩⟩
    rw [hu x s hs]
    exact hB' x s hs
  by_cases hb : BddAbove (Tempos D)
  swap
  · have h : ∀ t ∈ Ici (0 : ℝ), Ext D t := fun t ht => ext_of_not_bdd hb ht
    have hV : ∀ Ts, 0 < Ts → Compat D Ts (glue D (Ici 0) h) := fun Ts _ =>
      compat_glue D h subset_rfl fun T hT0 _ => Icc_subset_Ici_self
    have h1 : (0 : ℝ) ≤ max τ 0 + 1 := by linarith [le_max_right τ (0 : ℝ)]
    have h2 : (0 : ℝ) < max τ 0 + 2 := by linarith
    obtain ⟨⟨B, hB⟩, -⟩ := key _ h2 _ (hV _ h2) (max τ 0 + 1) ⟨h1, by linarith⟩
    exact ⟨B, fun x s hs => hB x s ⟨hs.1, by linarith [hs.2, le_max_left τ (0 : ℝ)]⟩⟩
  -- tempo maximal finito é impossível
  exfalso
  set Ts := sSup (Tempos D) with hTs_def
  have hTs : 0 < Ts := Tstar_pos hb hD
  have h : ∀ t ∈ Ico 0 Ts, Ext D t := fun t ht => ext_of_lt hD ht.1 ht.2
  set V := glue D (Ico 0 Ts) h with hV_def
  have hV : Compat D Ts V :=
    compat_glue D h Ico_subset_Ici_self fun T _ hT s hs => ⟨hs.1, hs.2.trans_lt hT⟩
  obtain ⟨C, hC⟩ := (hL (Ts + 1)).2.2.2.2.2 Ts (lt_add_one Ts)
  have hens : ∀ t ∈ Ico 0 Ts, ∫ x, gradSq (fatia (Ufis V) t) x ≤ C := by
    intro t ht
    obtain ⟨-, ef⟩ := key Ts hTs V hV t ht
    rw [← ef]
    exact (hC t ⟨ht.1, ht.2.le⟩).2.2
  set E := C / (4 * π ^ 2) with hE_def
  -- a enstrofia de Fourier de toda solução abaixo de `Ts` é `≤ E`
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
      have := hens 0 htT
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
      have := hens t htT
      rw [hx, enstrofia_eq_Q hF ht] at this
      rw [hE_def, le_div_iff₀ (by positivity)]
      linarith
  -- cota de peso 4 uniforme abaixo de `Ts` ⇒ contradição com a maximalidade
  refine explosao_peso4 hb hD (M := max D.M₀ (Bnd D.c D.M₀ (Q 0 D.v₀) E Ts)) ?_
  intro T hT0 hT v hv hd hh
  rcases eq_or_lt_of_le hT0 with hT0' | hTpos
  · subst hT0'
    have h0 : (fun ξ => v (ξ, 0)) = D.v₀ := funext fun ξ => sol_zero le_rfl hv ξ
    rw [h0]
    exact D.cota.mono (le_max_left _ _)
  · have := cota_continua hTpos hv hw hd hh (hQ T hT0 hT v hv hd hh) hT.le T ⟨hT0, le_rfl⟩
    exact this.mono (le_max_right _ _)

/-- (A) ⇒ O3. -/
theorem cota_de_clayA (hE : EnstrofiaGlobal) (h : ClayStatementA modeloNS) :
    EnstrophyAPrioriBound modeloNS := by
  rintro ⟨ν, u₀⟩ hd T hT _
  have hd' : Admissivel (ν, u₀) := hd
  obtain ⟨U, P, hG⟩ := h (ν, u₀) hd
  have hL := hE ν u₀ U P hd' hG
  obtain ⟨C, hC⟩ := (hL (T + 1)).2.2.2.2.2 T (lt_add_one T)
  have hg0 : 0 ≤ ∫ x, gradSq (fatia U 0) x :=
    integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hC0 : 0 ≤ C := hg0.trans (hC 0 ⟨le_rfl, hT.le⟩).2.2
  refine ⟨C, fun t ht => ?_⟩
  show sSup {E | ∃ T' U' P', t < T' ∧ SolucaoLocal ν u₀ T' U' P' ∧
    E = ∫ x, gradSq (fatia U' t) x} ≤ C
  refine Real.sSup_le ?_ hC0
  rintro E ⟨T', U', P', htT', hS', rfl⟩
  obtain ⟨B, hB⟩ := limitada_de_global hE ν u₀ U P hd' hG t
  have hu := ATK.NSUnico.unicidade hS' (hL (t + 1)) hd'.1 ht.1 htT' (lt_add_one t) hB
  have ef : fatia U' t = fatia U t := funext fun x => hu x t ⟨ht.1, le_rfl⟩
  rw [ef]
  exact (hC t ⟨ht.1, ht.2.le⟩).2.2

/-- (A) ⇒ O3. -/
theorem cota_de_clayAQ (hE : EnstrofiaGlobal) (h : ClayStatementA modeloNS) :
    EnstrophyAPrioriBoundQ modeloNS := by
  apply (EnstrophyAPrioriBound_iff_real modeloNS).mpr
  rintro ⟨ν, u₀⟩ hd T hT _
  have hd' : Admissivel (ν, u₀) := hd
  obtain ⟨U, P, hG⟩ := h (ν, u₀) hd
  have hL := hE ν u₀ U P hd' hG
  obtain ⟨C, hC⟩ := (hL (T + 1)).2.2.2.2.2 T (lt_add_one T)
  have hg0 : 0 ≤ ∫ x, gradSq (fatia U 0) x :=
    integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hC0 : 0 ≤ C := hg0.trans (hC 0 ⟨le_rfl, hT.le⟩).2.2
  refine ⟨C, fun t ht => ?_⟩
  show sSup {E | ∃ T' U' P', t < T' ∧ SolucaoLocal ν u₀ T' U' P' ∧
    E = ∫ x, gradSq (fatia U' t) x} ≤ C
  refine Real.sSup_le ?_ hC0
  rintro E ⟨T', U', P', htT', hS', rfl⟩
  obtain ⟨B, hB⟩ := limitada_de_global hE ν u₀ U P hd' hG t
  have hu := ATK.NSUnico.unicidade hS' (hL (t + 1)) hd'.1 ht.1 htT' (lt_add_one t) hB
  have ef : fatia U' t = fatia U t := funext fun x => hu x t ⟨ht.1, le_rfl⟩
  rw [ef]
  exact (hC t ⟨ht.1, ht.2.le⟩).2.2

/-- **O3 ⟺ (A)**: o produtor não é mais forte que o problema. -/
theorem produtorO3_iff (hE : EnstrofiaGlobal) :
    EnstrophyAPrioriBound modeloNS ↔ ClayStatementA modeloNS :=
  ⟨fun hO => ns_conditional ATK.NSCriterio.criterio hO, cota_de_clayA hE⟩

/-- O que um certificado de explosão precisa entregar. -/
structure CertificadoExplosao where
  ν : ℝ
  u₀ : E3 → E3
  T : ℝ
  U : E3 × ℝ → E3
  P : E3 × ℝ → ℝ
  admissivel : Admissivel (ν, u₀)
  solucao : SolucaoLocal ν u₀ T U P
  limitada : ∀ τ, 0 ≤ τ → τ < T → ∃ B, ∀ x, ∀ s ∈ Icc 0 τ, ‖U (x, s)‖ ≤ B
  explode : ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖U (x, t)‖

/-- **Certificado ⇒ ¬(A)**. -/
theorem refuta (hE : EnstrofiaGlobal) (c : CertificadoExplosao) : ¬ ClayStatementA modeloNS := by
  intro h
  obtain ⟨U', P', hG⟩ := h (c.ν, c.u₀) c.admissivel
  have hL := hE c.ν c.u₀ U' P' c.admissivel hG
  obtain ⟨M, hM⟩ := limitada_de_global hE c.ν c.u₀ U' P' c.admissivel hG c.T
  obtain ⟨x, t, ht, hlt⟩ := c.explode M
  obtain ⟨B, hB⟩ := c.limitada t ht.1 ht.2
  have hu := ATK.NSUnico.unicidade (hL (c.T + 1)) c.solucao c.admissivel.1 ht.1
    (lt_trans ht.2 (lt_add_one c.T)) ht.2 hB
  have e : U' (x, t) = c.U (x, t) := hu x t ⟨ht.1, le_rfl⟩
  have hle := hM x t ⟨ht.1, ht.2.le⟩
  rw [e] at hle
  exact absurd hlt (not_lt.mpr hle)

/-- Um certificado também derruba o produtor O3. -/
theorem certificado_nega_O3 (hE : EnstrofiaGlobal) (c : CertificadoExplosao) :
    ¬ EnstrophyAPrioriBound modeloNS :=
  fun hO => refuta hE c (ns_conditional ATK.NSCriterio.criterio hO)

end ATK.PonteNS

#print axioms ATK.PonteNS.limitada_de_global
#print axioms ATK.PonteNS.produtorO3_iff
#print axioms ATK.PonteNS.refuta
#print axioms ATK.PonteNS.certificado_nega_O3
