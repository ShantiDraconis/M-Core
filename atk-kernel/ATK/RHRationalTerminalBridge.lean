import ATK.NecessidadeRH
import ATK.UniversalContractsHistorical
import Mathlib.Algebra.Order.Floor.Semiring

/-! A rational upper enclosure of the actual Báez–Duarte residual.
The original universal contract uses rational sequences. This module supplies
its semantic bridge for a specific, exact interpretation, without assuming RH.
It does not supply the contract's much stronger O(1/n) uniform bound. -/
namespace ATK.RHRationalTerminalBridge
open Filter Topology
open ATK.Conditional.Riemann

noncomputable def q (n : ℕ) : ℚ :=
  (⌈((n : ℝ) + 1) * DN n⌉ : ℤ) / ((n : ℚ) + 1)

def Converges (a : ℕ → ℚ) : Prop :=
  Tendsto (fun n => (a n : ℝ)) atTop (𝓝 0)

theorem q_cast (n : ℕ) :
    (q n : ℝ) = (⌈((n : ℝ) + 1) * DN n⌉ : ℤ) / ((n : ℝ) + 1) := by
  simp [q, Rat.cast_div]

theorem enclosure_lower (n : ℕ) : DN n ≤ (q n : ℝ) := by
  rw [q_cast, le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  rw [mul_comm]
  exact Int.le_ceil _

theorem enclosure_upper (n : ℕ) :
    (q n : ℝ) < DN n + 1 / ((n : ℝ) + 1) := by
  rw [q_cast, div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  calc
    _ < ((n : ℝ) + 1) * DN n + 1 := Int.ceil_lt_add_one _
    _ = (DN n + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by
      field_simp

theorem q_converges_iff : Converges q ↔ Tendsto DN atTop (𝓝 0) := by
  constructor
  · intro h
    exact squeeze_zero DN_nonneg enclosure_lower h
  · intro h
    have hupper : Tendsto (fun n : ℕ => DN n + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using h.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact squeeze_zero (fun n => (DN_nonneg n).trans (enclosure_lower n))
      (fun n => (enclosure_upper n).le) hupper

theorem q_converges_iff_RH : Converges q ↔ RiemannHypothesis :=
  q_converges_iff.trans ATK.NecessidadeRH.rh_iff_DN.symm

/-- The bound-implies-convergence field of the historical producer is derivable
for the concrete rational enclosure; no separate convergence axiom is needed. -/
theorem bound_implies_convergence (K : ℚ)
    (h : ∀ n : ℕ, q n ≤ K / (n + 1)) : Converges q := by
  have hk : Tendsto (fun n : ℕ => (K : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply squeeze_zero (fun n => (DN_nonneg n).trans (enclosure_lower n)) _ hk
  intro n
  have hn : (q n : ℝ) ≤ (K : ℝ) / ((n : ℝ) + 1) := by
    exact_mod_cast h n
  simpa [div_eq_mul_inv] using hn

def producer_of_bound (K : ℚ) (hK : 0 ≤ K)
    (h : ∀ n : ℕ, q n ≤ K / (n + 1)) :
    ATK.Universal.RH.Producer q Converges :=
  ⟨K, hK, h, bound_implies_convergence K⟩

/-- Exact historical semantic-bridge field, specialized to the actual DN. -/
theorem bridge : ATK.Universal.RH.SemanticBridge q Converges RiemannHypothesis :=
  ⟨q_converges_iff_RH.mp⟩

/-- Replay the historical consumer with the bridge field filled.
The uniform-bound producer is deliberately still explicit. -/
theorem terminal_replay (p : ATK.Universal.RH.Producer q Converges) :
    RiemannHypothesis :=
  ATK.Universal.RH.terminal q Converges RiemannHypothesis p bridge

/-- A single concrete majorant supplies both original contract fields. -/
theorem rh_of_rational_bound (K : ℚ) (hK : 0 ≤ K)
    (h : ∀ n : ℕ, q n ≤ K / (n + 1)) : RiemannHypothesis :=
  terminal_replay (producer_of_bound K hK h)

end ATK.RHRationalTerminalBridge
#print axioms ATK.RHRationalTerminalBridge.q_cast
#print axioms ATK.RHRationalTerminalBridge.enclosure_lower
#print axioms ATK.RHRationalTerminalBridge.enclosure_upper
#print axioms ATK.RHRationalTerminalBridge.q_converges_iff
#print axioms ATK.RHRationalTerminalBridge.q_converges_iff_RH
#print axioms ATK.RHRationalTerminalBridge.bridge
#print axioms ATK.RHRationalTerminalBridge.terminal_replay

#print axioms ATK.RHRationalTerminalBridge.bound_implies_convergence
#print axioms ATK.RHRationalTerminalBridge.producer_of_bound
#print axioms ATK.RHRationalTerminalBridge.rh_of_rational_bound
