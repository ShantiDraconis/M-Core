import ATK.LURNI
import ATK.WilsonGroundSimplicity

/-!
Actual SU(N) Wilson operators at finite volume: exact sufficient uniform
physical rate from a bound on the coupling-volume-spacing budget.
The budget below is the already-certified explicit Doeblin constant,
not an assumed estimate on the unknown spectral gap.
-/
namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance budgetMS : MeasurableSpace (SU N) := borel _

/-- Exact logarithmic cost of the certified finite-volume Doeblin bound.
The second term records the conversion from lattice to physical spacing. -/
noncomputable def physicalDoeblinBudget (d L : ℕ) (N : Type*) [Fintype N]
    (a β : ℝ) : ℝ :=
  2 * |β| * (L : ℝ)^d * ((d : ℝ)+1)^2 * (1 + Fintype.card N) + Real.log a

/-- Exact algebraic conversion: the lower bound retains its positive
orientation at each finite cutoff and all physical scale parameters. -/
theorem physicalDoeblin_coefficient_exact {a : ℝ} (ha : 0 < a) (β : ℝ) :
    doeblinConstant (d := d) (L := L) (N := N) β / a =
      Real.exp (-physicalDoeblinBudget d L N a β) := by
  rw [doeblinConstant_exact]
  unfold physicalDoeblinBudget
  rw [show -(2 * |β| * (L : ℝ)^d * ((d : ℝ)+1)^2 *
      (1 + Fintype.card N) + Real.log a) =
    -2 * |β| * (L : ℝ)^d * ((d : ℝ)+1)^2 * (1 + Fintype.card N) - Real.log a by ring]
  rw [Real.exp_sub, Real.exp_log ha]

/-- This is an equivalence for the explicit certificate, not for the
unknown true operator rate. -/
theorem physicalDoeblin_budget_iff {a β B : ℝ} (ha : 0 < a) :
    Real.exp (-B) ≤ doeblinConstant (d := d) (L := L) (N := N) β / a ↔
      physicalDoeblinBudget d L N a β ≤ B := by
  rw [physicalDoeblin_coefficient_exact ha, Real.exp_le_exp]
  exact neg_le_neg_iff

/-- Actual spectral lower bound follows from the exact budget, with no
independent gap parameter required. -/
theorem wilson_physical_mass_of_budget {a β B : ℝ}
    (ha : 0 < a) (hb : 0 ≤ β) (hB : physicalDoeblinBudget d L N a β ≤ B) :
    ((Real.exp (-B) : ℝ) : EReal) ≤
      wilsonPhysicalRate (d := d) (L := L) (N := N) a β := by
  exact (EReal.coe_le_coe_iff.mpr ((physicalDoeblin_budget_iff (d := d) (L := L)
    (N := N) ha).mpr hB)).trans (wilson_physical_mass_lower ha hb)

/-- Direct consumer replay: uniform control in the given independent
family of volumes, couplings and spacings. No bound on the spacings
themselves is necessary in this sufficient direction. -/
theorem uniform_wilson_decay_of_budget {I : Type*}
    (L : I → ℕ) [∀ i, NeZero (L i)] (a β : I → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ β i)
    (hB : ∀ i, physicalDoeblinBudget d (L i) N (a i) (β i) ≤ B) :
    ∀ (i : I) (n : ℕ),
      ‖(excitedNormalized (d := d) (L := L i) (N := N) (β i))^n‖ ≤
        Real.exp (-a i * Real.exp (-B) * n) := by
  intro i
  exact (wilsonPhysicalRate_exact (d := d) (L := L i) (N := N) (ha i)).mp
    (wilson_physical_mass_of_budget (d := d) (L := L i) (N := N) (ha i) (hb i) (hB i))

/-- Exact uniformly positive coefficient iff the family of scalar Doeblin
budgets is bounded above. This only concerns the explicit certificate. -/
theorem uniform_doeblin_certificate_iff_budget {I : Type*}
    (L : I → ℕ) [∀ i, NeZero (L i)] (a β : I → ℝ)
    (ha : ∀ i, 0 < a i) :
    (∃ c : ℝ, 0 < c ∧ ∀ i,
      c ≤ doeblinConstant (d := d) (L := L i) (N := N) (β i) / a i) ↔
      ∃ B : ℝ, ∀ i, physicalDoeblinBudget d (L i) N (a i) (β i) ≤ B := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨-Real.log c, fun i => ?_⟩
    apply (physicalDoeblin_budget_iff (d := d) (L := L i) (N := N) (ha i)).mp
    simpa [Real.exp_log hc] using h i
  · rintro ⟨B,hB⟩
    refine ⟨Real.exp (-B), Real.exp_pos _, fun i => ?_⟩
    exact (physicalDoeblin_budget_iff (d := d) (L := L i) (N := N) (ha i)).mpr (hB i)

/-- A concrete, exactly controlled strong-coupling reciprocal-mesh family.
For lattice size L≥1, β(L)≥0, and the logarithmic budget equals zero.
No continuum limit of this family is asserted. -/
noncomputable def budgetCoupling (L : ℕ) (N : Type*) [Fintype N] : ℝ :=
  Real.log (L : ℝ) / (32 * (L : ℝ)^3 * (1 + Fintype.card N))

theorem budgetCoupling_nonneg :
    0 ≤ budgetCoupling L N := by
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  exact div_nonneg (Real.log_nonneg hL) (by positivity)

theorem reciprocalMesh_budget_exact :
    physicalDoeblinBudget 3 L N (1 / (L : ℝ)) (budgetCoupling L N) = 0 := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hcard : 0 < 1 + (Fintype.card N : ℝ) := by positivity
  unfold physicalDoeblinBudget
  rw [abs_of_nonneg (budgetCoupling_nonneg (L := L) (N := N)), one_div, Real.log_inv]
  unfold budgetCoupling
  push_cast
  field_simp
  <;> ring

/-- Exact finite Wilson witness on a nonconstant family of couplings:
physical decay rate ≥ 1 at every reciprocal lattice spacing. -/
theorem reciprocalMesh_actual_decay (n : ℕ) :
    ‖(excitedNormalized (d := 3) (L := L) (N := N) (budgetCoupling L N))^n‖ ≤
      Real.exp (-(1 / (L : ℝ))*n) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have ha : 0 < 1 / (L : ℝ) := one_div_pos.mpr hL
  have h := wilson_physical_mass_of_budget (d := 3) (L := L) (N := N)
    (B := 0) ha (budgetCoupling_nonneg (L := L) (N := N)) (le_of_eq reciprocalMesh_budget_exact)
  have hrate := (wilsonPhysicalRate_exact (d := 3) (L := L) (N := N) ha).mp h n
  simpa using hrate

end ATK.WilsonTransferPositive
#print axioms ATK.WilsonTransferPositive.physicalDoeblin_coefficient_exact
#print axioms ATK.WilsonTransferPositive.physicalDoeblin_budget_iff
#print axioms ATK.WilsonTransferPositive.wilson_physical_mass_of_budget
#print axioms ATK.WilsonTransferPositive.uniform_wilson_decay_of_budget
#print axioms ATK.WilsonTransferPositive.uniform_doeblin_certificate_iff_budget
#print axioms ATK.WilsonTransferPositive.budgetCoupling_nonneg
#print axioms ATK.WilsonTransferPositive.reciprocalMesh_budget_exact
#print axioms ATK.WilsonTransferPositive.reciprocalMesh_actual_decay

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance orientationMS : MeasurableSpace (SU N) := borel _

/-- Compare the actual finite-volume Doeblin coefficient and the mesh
without dividing by a disappearing scale. The reference rate is not a
free new spectral parameter. -/
theorem physicalDoeblin_dominance_iff {a β c : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) :
    c ≤ doeblinConstant (d := d) (L := L) (N := N) β / a ↔
    ATK.LURNI.realDominance c 1 ≤
      ATK.LURNI.realDominance (doeblinConstant (d := d) (L := L) (N := N) β) a := by
  apply ATK.LURNI.real_ratio_ge_iff_dominance _ ha hc
  rw [doeblinConstant_exact]
  exact (Real.exp_pos _).le

/-- Replay the genuine physical mass lower bound from a normalized
orientation comparison. No assumption about an upper bound on the rate. -/
theorem wilson_physical_mass_of_dominance {a β c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ β) (hc : 0 ≤ c)
    (h : ATK.LURNI.realDominance c 1 ≤
      ATK.LURNI.realDominance (doeblinConstant (d := d) (L := L) (N := N) β) a) :
    (c : EReal) ≤ wilsonPhysicalRate (d := d) (L := L) (N := N) a β :=
  (EReal.coe_le_coe_iff.mpr ((physicalDoeblin_dominance_iff (d := d) (L := L)
    (N := N) ha hc).mpr h)).trans (wilson_physical_mass_lower ha hb)

/-- Uniform oriented comparison directly reuses the genuine operator decay. -/
theorem uniform_wilson_decay_of_dominance {I : Type*} (L : I → ℕ)
    [∀ i, NeZero (L i)] (a β : I → ℝ) (c : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ β i) (hc : 0 ≤ c)
    (h : ∀ i, ATK.LURNI.realDominance c 1 ≤
      ATK.LURNI.realDominance
        (doeblinConstant (d := d) (L := L i) (N := N) (β i)) (a i)) :
    ∀ (i : I) (n : ℕ),
      ‖(excitedNormalized (d := d) (L := L i) (N := N) (β i))^n‖ ≤
        Real.exp (-a i * c * n) := by
  intro i
  exact (wilsonPhysicalRate_exact (d := d) (L := L i) (N := N) (ha i)).mp
    (wilson_physical_mass_of_dominance (d := d) (L := L i) (N := N) (ha i) (hb i) hc (h i))

#print axioms physicalDoeblin_dominance_iff
#print axioms wilson_physical_mass_of_dominance
#print axioms uniform_wilson_decay_of_dominance
end ATK.WilsonTransferPositive
