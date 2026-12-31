import ATK.BLJensen
import ATK.FechamentoO1
import Mathlib.NumberTheory.LSeries.HardyZ

open Complex Set
open scoped ENNReal
namespace ATK.RiemannMultiplicity540
open ATK.ZetaSimetria ATK.FechamentoO1

/-- The literal zero window, with its previous original historical type preserved. -/
def window (a b : ℝ) : Set ℂ := {s | s ∈ Z ∧ a < s.im ∧ s.im ≤ b}

theorem window_finite {a b : ℝ} (ha : 0 ≤ a) : (window a b).Finite :=
    (zerosAte_finito b).subset fun z hz => ⟨hz.1,ha.trans_lt hz.2.1,hz.2.2⟩

/-- A genuine zeta zero in the strip has a strictly positive finite order,
so the natural projection of the order is not a junk zero. -/
theorem zero_order_positive_finite {z : ℂ} (hz : z ∈ Z) :
    0 < analyticOrderNatAt riemannZeta z ∧ analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hne : z ≠ 1 := by intro h; have hs := hz.2.2; rw [h,Complex.one_re] at hs; exact (lt_irrefl 1) hs
  have hfin := ATK.BLJensen.zeta_order_ne_top hne
  have han : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hne)
  have hpos : analyticOrderAt riemannZeta z ≠ 0 := han.analyticOrderAt_ne_zero.mpr hz.1
  refine ⟨Nat.pos_of_ne_zero ?_,hfin⟩
  intro h
  apply hpos
  rw [←Nat.cast_analyticOrderNatAt hfin,h]
  rfl

/-- Count multiplicity as an exact finite sum of the genuine analytic orders. -/
noncomputable def windowMultiplicity (a b : ℝ) (ha : 0 ≤ a) : ℕ :=
  ∑ z ∈ (window_finite (b := b) ha).toFinset, analyticOrderNatAt riemannZeta z

noncomputable def positiveMultiplicity (b : ℝ) : ℕ :=
  ∑ z ∈ (zerosAte_finito b).toFinset, analyticOrderNatAt riemannZeta z

/-- Distinct zero count is bounded by count including multiplicities. -/
theorem ncard_le_multiplicity {a b : ℝ} (ha : 0 ≤ a) :
    (window a b).ncard ≤ windowMultiplicity a b ha := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (window_finite ha)]
  unfold windowMultiplicity
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro z hz
  have hw : z ∈ window a b := by simpa using hz
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (zero_order_positive_finite hw.1).1)

/-- Additivity of exact multiplicity over adjacent height windows. -/
theorem positiveMultiplicity_partition {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    positiveMultiplicity b = positiveMultiplicity a + windowMultiplicity a b ha := by
  classical
  have hset : zerosAte b = zerosAte a ∪ window a b := by
    ext z
    constructor
    · rintro ⟨hz,hpos,hb⟩
      by_cases hza : z.im ≤ a
      · exact Or.inl ⟨hz,hpos,hza⟩
      · exact Or.inr ⟨hz,lt_of_not_ge hza,hb⟩
    · rintro (⟨hz,hpos,hza⟩ | ⟨hz,hza,hzb⟩)
      · exact ⟨hz,hpos,hza.trans hab⟩
      · exact ⟨hz,ha.trans_lt hza,hzb⟩
  have hfin : (zerosAte_finito b).toFinset = (zerosAte_finito a).toFinset ∪ (window_finite (b := b) ha).toFinset := by
    ext z
    simp only [Set.Finite.mem_toFinset, Finset.mem_union]
    rw [hset]; rfl
  have hd : Disjoint (zerosAte_finito a).toFinset (window_finite (b := b) ha).toFinset := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    have hz' : z ∈ zerosAte a := by simpa using hz
    have hw' : z ∈ window a b := by simpa using hw
    have h1 := hz'.2.2
    have h2 := hw'.2.1
    exact (not_lt_of_ge h1) h2
  unfold positiveMultiplicity windowMultiplicity
  rw [hfin,Finset.sum_union hd]

/-- This is the exact bridge needed when the independent counting algorithm counts with multiplicity. -/
theorem encard_le_of_multiplicity_endpoints {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {A B n : ℕ} (hA : positiveMultiplicity a = A) (hB : positiveMultiplicity b = B)
    (hdiff : B-A ≤ n) : (window a b).encard ≤ n := by
  have h := positiveMultiplicity_partition ha hab
  rw [hA,hB] at h
  have hn := ncard_le_multiplicity (b := b) ha
  have hb : (window a b).ncard ≤ n := by omega
  exact Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨window_finite ha,hb⟩

end ATK.RiemannMultiplicity540
#print axioms ATK.RiemannMultiplicity540.window_finite
#print axioms ATK.RiemannMultiplicity540.zero_order_positive_finite
#print axioms ATK.RiemannMultiplicity540.ncard_le_multiplicity
#print axioms ATK.RiemannMultiplicity540.positiveMultiplicity_partition
#print axioms ATK.RiemannMultiplicity540.encard_le_of_multiplicity_endpoints
