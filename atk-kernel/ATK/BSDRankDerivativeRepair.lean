import ATK.MordellWeilGeral
import Mathlib.Analysis.Analytic.Order

/- Replace arbitrary independent numeric ranks (refuted historical
MCore.BSDArithmeticAnalyticData routes) by the actual elliptic curve L-series,
its entire continuation, and the actual Mordell-Weil rank.  The final
derivative estimates remain genuine BSD obligations, not assumptions of
arbitrary equality reinterpreted as proof. -/
namespace ATK.BSDRankDerivativeRepair

open ATK.LigacaoBSD

noncomputable def r (E : WeierstrassCurve ℚ) : ℕ := (postoMW E).toNat

def DerivativeCertificate (E : WeierstrassCurve ℚ) (F : ℂ → ℂ) : Prop :=
  (∀ k < r E, iteratedDeriv k F 1 = 0) ∧ iteratedDeriv (r E) F 1 ≠ 0

theorem rank_finite (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    postoMW E ≠ ⊤ := ATK.MordellWeilGeral.mordellWeil E hE

theorem rank_cast (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    (r E : ℕ∞) = postoMW E := ENat.natCast_toNat (rank_finite E hE)

theorem derivative_certificate_iff {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hE : E.IsElliptic) (hF : Continuacao E F) :
    DerivativeCertificate E F ↔ analyticOrderAt F 1 = postoMW E := by
  rw [← rank_cast E hE]
  exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hF.1.analyticAt 1)).symm

theorem rank_zero_iff_value {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : Continuacao E F) (hr : postoMW E = 0) :
    analyticOrderAt F 1 = postoMW E ↔ F 1 ≠ 0 := by
  rw [hr]
  exact (hF.1.analyticAt 1).analyticOrderAt_eq_zero

theorem rank_one_iff_derivative {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : Continuacao E F) (hr : postoMW E = 1) :
    analyticOrderAt F 1 = postoMW E ↔ F 1 = 0 ∧ deriv F 1 ≠ 0 := by
  rw [hr]
  have ha := analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (hF.1.analyticAt 1) (n := 1)
  constructor
  · intro h
    obtain ⟨hz,hd⟩ := ha.mp h
    exact ⟨by simpa using hz 0 (by decide), by simpa using hd⟩
  · rintro ⟨hz,hd⟩
    refine ha.mpr ⟨?_, by simpa using hd⟩
    intro k hk
    have hk0 : k = 0 := by omega
    simpa [hk0] using hz

theorem certificate_independent_of_continuation {E : WeierstrassCurve ℚ} {F G : ℂ → ℂ}
    (hF : Continuacao E F) (hG : Continuacao E G) :
    DerivativeCertificate E F ↔ DerivativeCertificate E G := by
  rw [continuacao_unica hF hG]

theorem clay_iff_derivative_producer :
    ClayBSD ↔ ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
      ∃ F : ℂ → ℂ, Continuacao E F ∧ DerivativeCertificate E F := by
  constructor
  · intro h E hE
    obtain ⟨F,hF,hr⟩ := h E hE
    exact ⟨F,hF,(derivative_certificate_iff hE hF).mpr hr⟩
  · intro h E hE
    obtain ⟨F,hF,hd⟩ := h E hE
    exact ⟨F,hF,(derivative_certificate_iff hE hF).mp hd⟩

-- Separate known low analytic-rank bridge from the genuine high-rank frontier.
def GenuineLowRank : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (F : ℂ → ℂ), E.IsElliptic → Continuacao E F →
    analyticOrderAt F 1 ≤ 1 → analyticOrderAt F 1 = postoMW E

def GenuineHighRank : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (F : ℂ → ℂ), E.IsElliptic → Continuacao E F →
    2 ≤ analyticOrderAt F 1 → analyticOrderAt F 1 = postoMW E

theorem low_rank_iff_two_values :
    GenuineLowRank ↔
      (∀ E : WeierstrassCurve ℚ, ∀ F : ℂ → ℂ, E.IsElliptic → Continuacao E F →
        F 1 ≠ 0 → postoMW E = 0) ∧
      (∀ E : WeierstrassCurve ℚ, ∀ F : ℂ → ℂ, E.IsElliptic → Continuacao E F →
        F 1 = 0 → deriv F 1 ≠ 0 → postoMW E = 1) := by
  constructor
  · intro h
    constructor
    · intro E F hE hF hv
      have ho := (hF.1.analyticAt 1).analyticOrderAt_eq_zero.mpr hv
      exact (h E F hE hF (by rw [ho]; exact zero_le)).symm.trans ho
    · intro E F hE hF hz hd
      have ho := (hF.1.analyticAt 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd
      exact (h E F hE hF (by rw [ho])).symm.trans ho
  · rintro ⟨h0,h1⟩ E F hE hF hle
    by_cases ho : analyticOrderAt F 1 = 0
    · rw [ho]
      exact (h0 E F hE hF ((hF.1.analyticAt 1).analyticOrderAt_eq_zero.mp ho)).symm
    · have hfin : analyticOrderAt F 1 ≠ ⊤ := by
        intro ht
        rw [ht] at hle
        simp at hle
      have hc := ENat.natCast_toNat hfin
      have hn : (analyticOrderAt F 1).toNat ≤ 1 := by
        rw [← hc] at hle
        exact_mod_cast hle
      have hnz : (analyticOrderAt F 1).toNat ≠ 0 := by
        intro hz
        apply ho
        rw [← hc,hz]
        rfl
      have hOne : analyticOrderAt F 1 = 1 := by
        rw [← hc,show (analyticOrderAt F 1).toNat = 1 by omega]; rfl
      have hd := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
        (hF.1.analyticAt 1) (n := 1)).mp hOne
      have hz : F 1 = 0 := by simpa using hd.1 0 (by decide)
      have hderiv : deriv F 1 ≠ 0 := by simpa using hd.2
      exact hOne.trans (h1 E F hE hF hz hderiv).symm

theorem clay_implies_low_high (h : ClayBSD) :
    GenuineLowRank ∧ GenuineHighRank := by
  constructor <;> intro E F hE hF _
  all_goals
    obtain ⟨G,hG,hord⟩ := h E hE
    rw [continuacao_unica hF hG]
    exact hord

theorem genuine_rank_split (hMod : Modularidade) :
    ClayBSD ↔ GenuineLowRank ∧ GenuineHighRank := by
  refine ⟨clay_implies_low_high, ?_⟩
  rintro ⟨hl,hh⟩ E hE
  obtain ⟨F,hF,hfin⟩ := hMod E hE
  refine ⟨F,hF,?_⟩
  by_cases h : analyticOrderAt F 1 ≤ 1
  · exact hl E F hE hF h
  · apply hh E F hE hF
    have hcast := ENat.natCast_toNat hfin
    rw [← hcast] at h ⊢
    have hn : 1 < (analyticOrderAt F 1).toNat := by
      exact_mod_cast (lt_of_not_ge h)
    exact_mod_cast (show 2 ≤ (analyticOrderAt F 1).toNat by omega)

end ATK.BSDRankDerivativeRepair

#print axioms ATK.BSDRankDerivativeRepair.rank_finite
#print axioms ATK.BSDRankDerivativeRepair.rank_cast
#print axioms ATK.BSDRankDerivativeRepair.derivative_certificate_iff
#print axioms ATK.BSDRankDerivativeRepair.rank_zero_iff_value
#print axioms ATK.BSDRankDerivativeRepair.rank_one_iff_derivative
#print axioms ATK.BSDRankDerivativeRepair.certificate_independent_of_continuation
#print axioms ATK.BSDRankDerivativeRepair.clay_iff_derivative_producer
#print axioms ATK.BSDRankDerivativeRepair.low_rank_iff_two_values
#print axioms ATK.BSDRankDerivativeRepair.clay_implies_low_high
#print axioms ATK.BSDRankDerivativeRepair.genuine_rank_split
