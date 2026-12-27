import ATK.NecessidadeRH

/-! Exact historical definitions from ClayRiemannProof/BaezDuarte/Defs.lean
and NecessityFramework.lean, original types retained, not the full Clay build.
The smoothed Mollifier ATK theorem is recovered, not the sharp-cutoff premises. -/
namespace ClayRiemannProof.BaezDuarte

open MeasureTheory Filter Topology Set

/-- `χ = 𝟙_(0,1]`. -/
noncomputable def chi (t : ℝ) : ℝ := Set.indicator (Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ)) t

/-- `ρ_k(t) = {1/(k t)}`. -/
noncomputable def rho (k : ℕ) (t : ℝ) : ℝ := Int.fract (1 / ((k : ℝ) * t))

/-- `‖χ − Σ_{k=1}^{N} c_k ρ_k‖²` em `L²((0,∞), dt)`. -/
noncomputable def residualSq (N : ℕ) (c : Fin N → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (chi t - ∑ k : Fin N, c k * rho (k.val + 1) t) ^ 2

/-- `D_N = d_N² = inf_c ‖χ − Σ_{k=1}^{N} c_k ρ_k‖²`. -/
noncomputable def DN (N : ℕ) : ℝ := ⨅ c : Fin N → ℝ, residualSq N c


end ClayRiemannProof.BaezDuarte

open MeasureTheory Set Real Filter Topology
open ClayRiemannProof.BaezDuarte
namespace ClayRiemannProof.BaezDuarte.NecessityFramework
noncomputable def lc (τ : ℝ) : ℂ := 1 / 2 + (τ : ℂ) * Complex.I

noncomputable def polD (a : ℕ → ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k : Fin N, (a (k.val + 1) : ℂ) * ((k.val + 1 : ℕ) : ℂ) ^ (-s)

noncomputable def erro (m : ℂ) (τ : ℝ) : ℝ := ‖(1 - riemannZeta (lc τ) * m) / lc τ‖ ^ 2

noncomputable def moll (ε : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) ^ (-ε)

noncomputable def J (ε : ℝ) : ℝ := ∫ τ, erro (riemannZeta (lc τ + ε))⁻¹ τ

def EntradaLittlewood (ε : ℝ) : Prop :=
  (∃ B : ℝ → ℝ, Integrable B ∧ ∀ N, ∀ᵐ τ, erro (polD (moll ε) N (lc τ)) τ ≤ B τ) ∧
    ∀ᵐ τ, Tendsto (fun N => polD (moll ε) N (lc τ)) atTop (𝓝 (riemannZeta (lc τ + ε))⁻¹)

def EntradasNecessidade : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), EntradaLittlewood ε) ∧ Tendsto J (𝓝[>] 0) (𝓝 0)

theorem DN_exact : DN = ATK.Conditional.Riemann.DN := rfl

theorem necessidade_sem_entradas : RiemannHypothesis → Tendsto DN atTop (𝓝 0) := by
  rw [DN_exact]
  exact ATK.NecessidadeRH.necessidade

theorem rh_iff_DN_sem_entradas : RiemannHypothesis ↔ Tendsto DN atTop (𝓝 0) := by
  rw [DN_exact]
  exact ATK.NecessidadeRH.rh_iff_DN

-- Exact original consumer type; the input is demonstrably redundant.
theorem necessidade_de_entradas (_h : RiemannHypothesis → EntradasNecessidade) :
    RiemannHypothesis → Tendsto DN atTop (𝓝 0) := necessidade_sem_entradas

theorem rh_iff_DN_of_entradas (_h : RiemannHypothesis → EntradasNecessidade) :
    RiemannHypothesis ↔ Tendsto DN atTop (𝓝 0) := rh_iff_DN_sem_entradas

#print axioms DN_exact
#print axioms necessidade_sem_entradas
#print axioms rh_iff_DN_sem_entradas
#print axioms necessidade_de_entradas
#print axioms rh_iff_DN_of_entradas
#print axioms ATK.NecessidadeRH.necessidade
end ClayRiemannProof.BaezDuarte.NecessityFramework
