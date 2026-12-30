import ATK.OrientedZero
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Condicional — Hipótese de Riemann (rota Nyman–Beurling / Báez-Duarte)

Enunciado-alvo: `RiemannHypothesis` **da própria Mathlib** (fidelidade: OFICIAL).

Objetos concretos (nada abstrato):
* `chi t = 𝟙_(0,1](t)`, `rho k t = {1/(k t)}` (parte fracionária);
* `DN N = inf_c ∫_{(0,∞)} (χ − Σ_{k=1}^{N} c_k ρ_k)²` — o quadrado da distância de Báez-Duarte.

Forma condicional:

  `BaezDuarteCriterion → UniformLogBound → RiemannHypothesis`

* `BaezDuarteCriterion` (PONTE, teorema publicado; não formalizado na Mathlib):
  D_N → 0 ⇒ RH. Nyman (1950), Beurling (1955), Báez-Duarte (2003).
* `UniformLogBound` (ABERTA; terminal do lane `m-core-riemann`):
  ∃ K, ∀ N, D_N ≤ K / log(N+2). É mais forte que RH (conjectura de
  Báez-Duarte–Balazard–Landreau–Saias sobre a taxa d_N² ≍ 1/log N).

Observação: o integrando é sempre integrável (limitado perto de 0 e O(1/t²) no infinito),
então `DN` coincide com a distância matemática; o condicional não depende disso.
-/

namespace ATK.Conditional.Riemann

open MeasureTheory Filter Topology Set

/-- `χ = 𝟙_(0,1]`. -/
noncomputable def chi (t : ℝ) : ℝ := Set.indicator (Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ)) t

/-- `ρ_k(t) = {1/(k t)}`. -/
noncomputable def rho (k : ℕ) (t : ℝ) : ℝ := Int.fract (1 / ((k : ℝ) * t))

/-- `‖χ − Σ_{k=1}^{N} c_k ρ_k‖²` em `L²((0,∞), dt)`. -/
noncomputable def residualSq (N : ℕ) (c : Fin N → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (chi t - ∑ k : Fin N, c k * rho (k.val + 1) t) ^ 2

/-- `D_N = d_N²`. -/
noncomputable def DN (N : ℕ) : ℝ := ⨅ c : Fin N → ℝ, residualSq N c

theorem DN_nonneg (N : ℕ) : 0 ≤ DN N :=
  Real.iInf_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem concrete_residualSq_nonneg (N : ℕ) (c : Fin N → ℝ) : 0 ≤ residualSq N c :=
  integral_nonneg fun _ => sq_nonneg _

theorem concrete_DN_le_residualSq (N : ℕ) (c : Fin N → ℝ) : DN N ≤ residualSq N c :=
  ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact concrete_residualSq_nonneg N c⟩ c

/-- Acrescentar o gerador `ρ_{N+1}` com coeficiente 0 não muda o resíduo. -/
theorem concrete_residualSq_extend (N : ℕ) (c : Fin N → ℝ) :
    residualSq (N + 1) (Fin.snoc c 0) = residualSq N c := by
  unfold residualSq
  congr 1
  funext t
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **`D_N` é decrescente.** -/
theorem concrete_DN_antitone : Antitone DN := by
  refine antitone_nat_of_succ_le fun N => le_ciInf fun c => ?_
  exact (concrete_DN_le_residualSq (N + 1) (Fin.snoc c 0)).trans_eq (concrete_residualSq_extend N c)


/-- **`D_N` converge**, e o limite é `D_∞ = inf_N D_N`. -/
theorem concrete_DN_tendsto_iInf : Tendsto DN atTop (𝓝 (⨅ N, DN N)) :=
  tendsto_atTop_ciInf concrete_DN_antitone ⟨0, by rintro _ ⟨N, rfl⟩; exact DN_nonneg N⟩

/-- **O1 ⟺ `D_∞ = 0`.** -/
theorem concrete_O1_iff_iInf_zero : Tendsto DN atTop (𝓝 0) ↔ ⨅ N, DN N = 0 := by
  constructor
  · intro h; exact tendsto_nhds_unique concrete_DN_tendsto_iInf h
  · intro h; rw [← h]; exact concrete_DN_tendsto_iInf


/-- PONTE (Nyman–Beurling–Báez-Duarte): `D_N → 0 ⇒ RH`. -/
def BaezDuarteCriterion : Prop :=
  Tendsto DN atTop (𝓝 0) → RiemannHypothesis

/-- HIPÓTESE ABERTA: majorante uniforme `D_N ≤ K / log(N+2)`. -/
def UniformLogBound : Prop :=
  ∃ K : ℝ, ∀ N : ℕ, DN N ≤ K / Real.log ((N : ℝ) + 2)

/-- Passo certificado: o majorante força `D_N → 0`. -/
theorem DN_tendsto_zero (h : UniformLogBound) : Tendsto DN atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := h
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hmaj : Tendsto (fun N : ℕ => K / Real.log ((N : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj DN_nonneg hK

/-- **Condicional RH.** -/
theorem riemann_conditional (hBridge : BaezDuarteCriterion) (hOpen : UniformLogBound) :
    RiemannHypothesis :=
  hBridge (DN_tendsto_zero hOpen)

/-- Minimal convergence target; no prescribed rate. -/
def WeakBound : Prop := Tendsto DN atTop (𝓝 0)

/-- Minimal convergence target; no prescribed rate. -/
def WeakBoundQ : Prop := ATK.OrientedZero.QualifiedZero .variational (⨅ N, DN N)

/-- Explicit material gap for the weak route. -/
def GapCertificate : Prop := WeakBound

/-- Exact equivalence for the unchanged concrete residual infimum. -/
theorem weak_iff_tendsto : WeakBoundQ ↔ Tendsto DN atTop (𝓝 0) := by
  rw [concrete_O1_iff_iInf_zero]
  exact ATK.OrientedZero.qualified_iff .variational _

theorem gap_iff_tendsto : GapCertificate ↔ Tendsto DN atTop (𝓝 0) :=
  Iff.rfl

theorem strong_implies_weak (h : UniformLogBound) : WeakBound :=
  DN_tendsto_zero h

theorem strong_implies_weakQ (h : UniformLogBound) : WeakBoundQ :=
  weak_iff_tendsto.mpr (DN_tendsto_zero h)

/-- Conditional endpoint: the published bridge is not yet formalized here. -/
theorem weak_endpoint (hBridge : BaezDuarteCriterion)
    (hGap : GapCertificate) : RiemannHypothesis :=
  hBridge hGap

/-- Conditional endpoint: the published bridge is not yet formalized here. -/
theorem weak_endpointQ (hBridge : BaezDuarteCriterion)
    (hGap : GapCertificate) : RiemannHypothesis := by
  first
  | exact weak_endpoint
  | (apply weak_endpoint <;> assumption)

end ATK.Conditional.Riemann

#print axioms ATK.Conditional.Riemann.strong_implies_weak
#print axioms ATK.Conditional.Riemann.weak_endpoint

#print axioms ATK.Conditional.Riemann.DN_nonneg
#print axioms ATK.Conditional.Riemann.DN_tendsto_zero
#print axioms ATK.Conditional.Riemann.riemann_conditional

#print axioms ATK.Conditional.Riemann.concrete_DN_antitone
#print axioms ATK.Conditional.Riemann.weak_iff_tendsto
#print axioms ATK.Conditional.Riemann.gap_iff_tendsto
