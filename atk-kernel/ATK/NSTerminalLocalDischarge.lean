import ATK.NSCriterio

/-! The genuine Clay-A model: remove zero data and the local Picard interval
from the O3 obligation. No assumption of global existence or modification
of the model. The weak–strong uniqueness theorem controls *every* value
in the supremum defining modeloNS.enstrophy. -/
open MeasureTheory Set Real
open scoped ContDiff SchwartzMap
open ATK.LigacaoNS
open ATK.Conditional.NavierStokes
open ATK.NSFourierBase ATK.NSPicard ATK.NSRegular ATK.NSFisico ATK.NSCampos
  ATK.NSEquacao ATK.NSPlancherel ATK.NSLocal ATK.NSMaximal ATK.NSCriterio
namespace ATK.NSTerminalLocalDischarge

theorem zero_local (ν T : ℝ) :
    SolucaoLocal ν (fun _ => 0) T (fun _ => 0) (fun _ => 0) := by
  refine ⟨contDiffOn_const, contDiffOn_const, fun _ => rfl,
    fun x t _ => ?_, fun x t _ => ?_, fun T' _ => ⟨0, fun t _ => ?_⟩⟩
  · simp [NSEq, conv, lap, grad, fatia_eq, dX_const_fun, dX_const]
  · simpa [fatia_eq] using div_zero x
  · simp [EnergiaAte, gradSq, fatia_eq, dX_const]
    have h : gradSq (fun _ : E3 => (0 : E3)) = fun _ => 0 := funext fun x => by simp [gradSq, dX_const]
    rw [h]
    exact integrable_zero _ _ _

theorem zero_enstrophy (ν : ℝ) (hν : 0 < ν) (t : ℝ) (ht : 0 ≤ t) :
    modeloNS.enstrophy (ν, fun _ => 0) t = 0 := by
  let S : Set ℝ := {E | ∃ T U P, t < T ∧ SolucaoLocal ν (fun _ => 0) T U P ∧
    E = ∫ x, gradSq (fatia U t) x}
  change sSup S = 0
  have hs : S = {0} := by
    ext E
    constructor
    · rintro ⟨T,U,P,hT,hL,rfl⟩
      have h := ATK.NSUnico.unicidade hL (zero_local ν (t+1)) hν ht hT
        (lt_add_one t) (B := 0) (by simp)
      have hf : fatia U t = fun _ => 0 := funext fun x => h x t ⟨ht,le_rfl⟩
      simp [hf, gradSq, dX_const]
    · intro hE
      have he : E = 0 := by simpa using hE
      refine ⟨t+1,fun _ => 0, fun _ => 0, lt_add_one t, zero_local ν _, ?_⟩
      simp [he, gradSq, fatia_eq, dX_const]
  rw [hs, csSup_singleton]

/-- The zero-data specialization of the exact existing O3 consumer. -/
theorem O3_zero (ν : ℝ) (hν : 0 < ν) (T : ℝ) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν, fun _ => 0) t ≤ B :=
  ⟨0, fun t ht => le_of_eq (zero_enstrophy ν hν t ht.1)⟩

/-- Quantitative transport into the actual supremum: the regular comparison
solution need not be the one originally selected by SmoothOn. -/
theorem model_enstrophy_eq {ν : ℝ} (hν : 0 < ν) {u₀ : E3 → E3}
    {S : ℝ} {U : E3 × ℝ → E3} {P : E3 × ℝ → ℝ}
    (hL : SolucaoLocal ν u₀ S U P)
    {t : ℝ} (ht : t ∈ Ico 0 S) {B : ℝ}
    (hB : ∀ x, ∀ s ∈ Icc 0 t, ‖U (x,s)‖ ≤ B) :
    modeloNS.enstrophy (ν,u₀) t = ∫ x, gradSq (fatia U t) x := by
  change sSup {E | ∃ T U' P', t < T ∧ SolucaoLocal ν u₀ T U' P' ∧
    E = ∫ x, gradSq (fatia U' t) x} = _
  have hs : {E | ∃ T U' P', t < T ∧ SolucaoLocal ν u₀ T U' P' ∧
    E = ∫ x, gradSq (fatia U' t) x} = {∫ x, gradSq (fatia U t) x} := by
    ext E
    constructor
    · rintro ⟨T,U',P',hT,hL',rfl⟩
      have hu := ATK.NSUnico.unicidade hL' hL hν ht.1 hT ht.2 hB
      have hf : fatia U' t = fatia U t := funext fun x => hu x t ⟨ht.1,le_rfl⟩
      simp [hf]
    · intro hE
      refine ⟨S,U,P,ht.2,hL,?_⟩
      simpa using hE
  rw [hs,csSup_singleton]

/-- Uniform enstrophy on the entire explicit Picard horizon, even if the
model takes the supremum over local solutions of different lengths. -/
theorem O3_picard (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3)
    (hdiv0 : ∀ x, div u₀ x = 0) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 (T₀ (dadoNS ν hν u₀).c (dadoNS ν hν u₀).M₀),
      modeloNS.enstrophy (ν, (u₀ : E3 → E3)) t ≤ B := by
  let D := dadoNS ν hν u₀
  obtain ⟨v,hv,hd,hh⟩ := ext_local (D := D) ⟨ip_v0 u₀ hdiv0,herm_v0 u₀⟩
  have hT := T₀_pos D.hc D.M₀
  have hF := solF_of_sol hν hT hv hd hh
  have hL := solucaoLocal_de_sol hν hT hv hd hh
  obtain ⟨C,hC⟩ := cota_energia hF.reg0
  obtain ⟨R,hR⟩ := hv.cota
  refine ⟨C,fun t ht => ?_⟩
  have ht' : t ∈ Ico 0 (T₀ D.c D.M₀) := ht
  rw [model_enstrophy_eq hν hL ht' (B := R * Kp 4)
    (fun x s _ => norm_Ufis_le hv hF hR x s)]
  have hclosed : t ∈ Icc 0 (T₀ D.c D.M₀) := Ico_subset_Icc_self ht'
  rw [(enstrofia_Ufis hF hclosed).2]
  exact (hC t hclosed).2

/-- Real remaining O3 obligation: nonzero Schwartz data and horizons longer
than the explicit Picard horizon. -/
def O3BeyondPicard : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzMap E3 E3), (∀ x, div u₀ x = 0) →
    (u₀ : E3 → E3) ≠ (fun _ => 0) →
    ∀ T : ℝ, T₀ (dadoNS ν hν u₀).c (dadoNS ν hν u₀).M₀ < T →
      modeloNS.SmoothOn (ν,(u₀ : E3 → E3)) T →
      ∃ B, ∀ t ∈ Ico 0 T, modeloNS.enstrophy (ν,(u₀ : E3 → E3)) t ≤ B

theorem O3_iff_beyond_picard :
    EnstrophyAPrioriBoundQ modeloNS ↔ O3BeyondPicard := by
  rw [EnstrophyAPrioriBound_iff_real]
  constructor
  · intro h ν hν u₀ hdiv hne T hT hS
    exact h (ν,(u₀ : E3 → E3)) ⟨hν,⟨u₀,rfl⟩,hdiv⟩ T
      ((T₀_pos (dadoNS ν hν u₀).hc _).trans hT) hS
  · intro h d hd T hT hS
    obtain ⟨ν,u⟩ := d
    obtain ⟨hν,⟨u₀,hu⟩,hdiv⟩ := hd
    change 0 < ν at hν
    change (u₀ : E3 → E3) = u at hu
    subst u
    by_cases hz : (u₀ : E3 → E3) = fun _ => 0
    · simpa only [hz] using O3_zero ν hν T
    by_cases hl : T ≤ T₀ (dadoNS ν hν u₀).c (dadoNS ν hν u₀).M₀
    · obtain ⟨B,hB⟩ := O3_picard ν hν u₀ hdiv
      exact ⟨B,fun t ht => hB t ⟨ht.1,ht.2.trans_le hl⟩⟩
    · exact h ν hν u₀ hdiv hz T (lt_of_not_ge hl) hS

theorem clayA_of_beyond_picard (h : O3BeyondPicard) : ClayStatementA modeloNS :=
  ns_conditional ATK.NSCriterio.criterio ((ATK.Conditional.NavierStokes.EnstrophyAPrioriBound_iff_real _).mp (O3_iff_beyond_picard.mpr h))

end ATK.NSTerminalLocalDischarge
#print axioms ATK.NSTerminalLocalDischarge.zero_local
#print axioms ATK.NSTerminalLocalDischarge.zero_enstrophy
#print axioms ATK.NSTerminalLocalDischarge.O3_zero
#print axioms ATK.NSTerminalLocalDischarge.model_enstrophy_eq
#print axioms ATK.NSTerminalLocalDischarge.O3_picard
#print axioms ATK.NSTerminalLocalDischarge.O3_iff_beyond_picard
#print axioms ATK.NSTerminalLocalDischarge.clayA_of_beyond_picard
