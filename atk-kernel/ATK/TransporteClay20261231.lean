import ATK.RHCadeiaJanelas20261231

-- Serve a: rh. Transporte das definições do clay-riemann-proof (repositório do usuário) para o modelo do
-- kernel. As janelas continuam hipóteses numéricas. Sem baixa.

/-! # Transporte clay-riemann-proof → kernel

O bloqueio do #523 dizia que o transporte das definições do clay-riemann-proof para o modelo do kernel não estava
estabelecido. As definições de origem (commit 63e962fe) são reproduzidas aqui sem mudança de conteúdo:

* `Zeta/Symmetry.lean`: `Z := {s | riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}` — a mesma de `ATK.ZetaSimetria.Z`;
* `Turing.lean`: `Janela`, `JanelaNaReta`;
* `Paridade.lean`: `NaJanela` (a mesma `Janela`);
* `FiniteWorlds.lean`: `RHateZ (Z : ℕ)` (zeros não triviais com `|Im s| ≤ Z`).

Provado: `janelaNaReta_iff` (definicional), `naJanela_ncard` (contagens = `N`), `rhateZ_to_sup` (o `RHateZ`
de origem implica o `RHateSup` do kernel) e `rh_ate_aq_de_clay`: as 45 hipóteses do clay-riemann-proof
(Platt–Trudgian e as 44 janelas, na forma de origem) dão `RHateSup 3000209302471` no kernel.
-/

namespace ATK.TransporteClay
open ATK.RHJanelas ATK.RHCadeia

/-- `ClayRiemannProof.Turing.Janela` (cópia literal). -/
def ClayJanela (T₁ T₂ : ℝ) : Set ℂ := {s | s ∈ ATK.ZetaSimetria.Z ∧ T₁ < s.im ∧ s.im ≤ T₂}
/-- `ClayRiemannProof.Turing.JanelaNaReta` (cópia literal). -/
def ClayJanelaNaReta (T₁ T₂ : ℝ) : Prop := ∀ s ∈ ClayJanela T₁ T₂, s.re = 1 / 2
/-- `ClayRiemannProof.FiniteWorlds.RHateZ` (cópia literal). -/
def ClayRHateZ (Z : ℕ) : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → |s.im| ≤ Z → s.re = 1 / 2

theorem clayJanela_eq (a b : ℝ) : ClayJanela a b = Janela a b := rfl

theorem janelaNaReta_iff (a b : ℝ) : ClayJanelaNaReta a b ↔ NaReta a b := Iff.rfl

/-- `ClayRiemannProof.Paridade.NaJanela` é a mesma janela: as contagens de origem são `N`. -/
theorem naJanela_ncard (a b : ℝ) : (ClayJanela a b).ncard = N a b := rfl

theorem rhateZ_to_sup {T : ℕ} (h : ClayRHateZ T) : RHateSup T := by
  intro s hs hpos hT
  obtain ⟨hz, h0, h1⟩ := hs
  refine h s hz ?_ ?_ ?_
  · rintro ⟨n, rfl⟩
    simp only [Complex.mul_re] at h0
    norm_num at h0
    linarith [n.cast_nonneg (α := ℝ)]
  · rintro rfl; norm_num at h1
  · rw [abs_of_pos hpos]; exact hT

/-- As hipóteses do clay-riemann-proof, na forma de origem, dão RH até 3 000 209 302 471 no kernel. -/
theorem rh_ate_aq_de_clay (hPT : ClayRHateZ 3000175332800) (hc : Cadeia fronteiras) :
    RHateSup 3000209302471 :=
  rh_ate_aq.1 ⟨by exact_mod_cast rhateZ_to_sup hPT, hc⟩

#print axioms clayJanela_eq
#print axioms janelaNaReta_iff
#print axioms naJanela_ncard
#print axioms rhateZ_to_sup
#print axioms rh_ate_aq_de_clay
end ATK.TransporteClay
