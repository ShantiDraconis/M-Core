import ATK.Oraculo.Folhas20261229
import ATK.SubelosRH
import ATK.MapaLacunas

/-!
# Lógica da coexistência nas 11 folhas (29/12/2026)

Cada folha aberta do FINAL_ROOT real é um `∀`: `folha ↔ ∀ j, G j`. Cada peça `G j` é consequência da
folha (`peca_de_*`), e as peças que o kernel já prova coexistem com a folha sem citá-la. O que sobra é o
**resíduo** de cada folha, com nome próprio.

Lei geral (`coexistencia`): se `folha ↔ ∀ j, G j` e as peças de `S` estão provadas, então
`folha ↔ ∀ j ∉ S, G j`. Consequência (`ATK.MapaLacunas.sem_elo_estritamente_mais_fraco`): o resíduo
inteiro é sempre equivalente à folha; o que a decomposição dá é a localização do que falta.

Teste anticircular, por folha: a decomposição é rejeitada quando há uma única peça aberta, porque ela
sozinha (com as provadas) já implica a folha. É o caso do P vs NP por função característica: só existe
uma `χ` relevante, a de `SAT`.

Nada aqui fecha uma folha. Compilado no Lean 4.34.1 local; o pino 4.35 aguarda decisão.
-/

namespace ATK.Oraculo.Coexistencia

open ATK.Termos

/-! ## Lei geral -/

/-- Retirar as peças provadas não muda a folha. -/
theorem coexistencia {ι : Sort*} {folha : Prop} {G : ι → Prop} {S : ι → Prop}
    (h : folha ↔ ∀ j, G j) (hS : ∀ j, S j → G j) : folha ↔ ∀ j, ¬ S j → G j := by
  rw [h]
  constructor
  · exact fun hG j _ => hG j
  · intro hR j
    by_cases hj : S j
    · exact hS j hj
    · exact hR j hj

/-- Com uma única peça aberta `j₀`, ela e as provadas implicam a folha: rejeição anticircular. -/
theorem rejeicao_peca_unica {ι : Sort*} {folha : Prop} {G : ι → Prop} {S : ι → Prop} {j₀ : ι}
    (h : folha ↔ ∀ j, G j) (hS : ∀ j, S j → G j) (hunica : ∀ j, ¬ S j → j = j₀) :
    G j₀ → folha := by
  intro hg
  refine h.mpr fun j => ?_
  by_cases hj : S j
  · exact hS j hj
  · exact (hunica j hj) ▸ hg

/-! ## RH: peças `Z σ₀` (semiplano `Re s ≥ σ₀` sem zeros) -/

/-- Peça provada: todo `σ₀ ≥ 1` (`Z_um`, `Z_mono`). -/
theorem rh_pecas_provadas {σ₀ : ℝ} (h : 1 ≤ σ₀) : ATK.SubelosRH.Z σ₀ :=
  ATK.SubelosRH.Z_mono h ATK.SubelosRH.Z_um

/-- Cada peça é consequência da folha. -/
theorem rh_peca_de_folha (h : RH.produtorQ) {σ₀ : ℝ} (hσ : 1 / 2 < σ₀) : ATK.SubelosRH.Z σ₀ :=
  ATK.SubelosRH.Z_de_rh (RH.exato.mp h) hσ

/-- **Resíduo de RH**: as faixas `1/2 < σ₀ < 1`. -/
def ResiduoRH : Prop := ∀ σ₀ : ℝ, 1 / 2 < σ₀ → σ₀ < 1 → ATK.SubelosRH.Z σ₀

theorem rh_iff_residuo : RH.produtorQ ↔ ResiduoRH := by
  rw [RH.exato, ATK.SubelosRH.rh_iff_Z]
  constructor
  · exact fun h σ₀ h1 _ => h σ₀ h1
  · intro h σ₀ hσ
    by_cases h1 : σ₀ < 1
    · exact h σ₀ hσ h1
    · exact rh_pecas_provadas (not_lt.mp h1)

/-! ## Beal: peças por triplo de expoentes residual -/

/-- Peça do triplo `(x, y, z)`. -/
def PecaBeal (x y z : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a ^ x + b ^ y ≠ c ^ z

/-- **Resíduo de Beal**: todos os triplos de `ResidualFinal`. -/
def ResiduoBeal : Prop := ∀ x y z : ℕ, ATK.BealCompleto.ResidualFinal x y z → PecaBeal x y z

theorem beal_iff_residuo : ATK.BealCompleto.ExclusaoResidualFinal ↔ ResiduoBeal :=
  ⟨fun h x y z hr a b c ha hb hc hab => h a b c x y z ha hb hc hr hab,
   fun h a b c x y z ha hb hc hr hab => h x y z hr a b c ha hb hc hab⟩

/-! ## NS, BSD, Hodge, YM: peças pontuais -/

/-- NS: peça do dado inicial `u₀`. -/
def PecaNS (M : ATK.Conditional.NavierStokes.NSModel) (u₀ : M.Data) : Prop :=
  M.Admissible u₀ → ∀ T : ℝ, 0 < T → M.SmoothOn u₀ T → ∃ B, ∀ t ∈ Set.Ico 0 T, M.enstrophy u₀ t ≤ B

theorem ns_iff_pecas (M : ATK.Conditional.NavierStokes.NSModel) :
    NS.produtorO3 M ↔ ∀ u₀, PecaNS M u₀ :=
  ATK.Conditional.NavierStokes.EnstrophyAPrioriBound_iff_real M

/-- BSD B6 (posto analítico ≤ 1), O6 (≥ 2) e O7 (fórmula refinada): peça da curva `E`. -/
def PecaB6 (M : ATK.Conditional.BSD.BSDModel) (E : M.Curve) : Prop :=
  M.analyticRank E ≤ 1 → M.rank E = M.analyticRank E
def PecaO6 (M : ATK.Conditional.BSD.BSDModel) (E : M.Curve) : Prop :=
  2 ≤ M.analyticRank E → M.rank E = M.analyticRank E
def PecaO7 (M : ATK.Conditional.BSD.BSDModel) (E : M.Curve) : Prop := M.RefinedFormula E

theorem b6_iff_pecas (M) : BSD.ponteB6 M ↔ ∀ E, PecaB6 M E := Iff.rfl
theorem o6_iff_pecas (M) : BSD.produtorO6 M ↔ ∀ E, PecaO6 M E :=
  ATK.Conditional.BSD.rankOpen_iff_eq M
theorem o7_iff_pecas (M) : BSD.produtorO7 M ↔ ∀ E, PecaO7 M E := Iff.rfl

/-- As peças B6 e O6 da mesma curva coexistem: juntas dão `rank = posto analítico` sem citar BSD. -/
theorem b6_o6_coexistem {M : ATK.Conditional.BSD.BSDModel} {E : M.Curve}
    (h6 : PecaB6 M E) (h66 : PecaO6 M E) : M.rank E = M.analyticRank E := by
  rcases Nat.lt_or_ge (M.analyticRank E) 2 with h | h
  · exact h6 (by omega)
  · exact h66 h

/-- Hodge B5 e O5: peça da variedade `X` em grau `p`. -/
def PecaB5 (M : ATK.Conditional.Hodge.HodgeModel) (X : M.Variety) (p : ℕ) : Prop :=
  M.SmoothProjective X → ∀ α : M.Class X p, p ≤ 1 ∨ M.dim X ≤ p + 1 → M.IsHodge α → M.IsAlgebraic α
def PecaO5 (M : ATK.Conditional.Hodge.HodgeModel) (X : M.Variety) (p : ℕ) : Prop :=
  M.SmoothProjective X → ∀ α : M.Class X p, 2 ≤ p → p + 2 ≤ M.dim X → M.IsHodge α → M.IsAlgebraic α

theorem b5_iff_pecas (M) : Hodge.ponteB5 M ↔ ∀ X p, PecaB5 M X p :=
  ⟨fun h X p hX α => h X hX p α, fun h X hX p α => h X p hX α⟩
theorem o5_iff_pecas (M) : Hodge.produtorO5 M ↔ ∀ X p, PecaO5 M X p :=
  (ATK.Conditional.Hodge.middleClassical_iff M).trans
    ⟨fun h X p hX α => h X hX p α, fun h X hX p α => h X p hX α⟩

/-- YM B7 e O8: peça do grupo `G`. -/
def PecaB7 (M : ATK.Conditional.YangMills.YMModel) (G : M.Group) : Prop :=
  ∀ μ : M.Euclidean, M.OSAxioms G μ →
    M.IsQuantumYM G (M.reconstruct μ) ∧ ∀ m : ℝ, M.ClusterRate μ m → M.GapAtLeast (M.reconstruct μ) m
def PecaO8 (M : ATK.Conditional.YangMills.YMModel) (G : M.Group) : Prop :=
  M.CompactSimple G → ∃ μ, M.OSAxioms G μ ∧ ∃ m, 0 < m ∧ M.ClusterRate μ m

theorem b7_iff_pecas (M) : YM.ponteB7 M ↔ ∀ G, PecaB7 M G := Iff.rfl
theorem o8_iff_pecas (M) : YM.produtorO8 M ↔ ∀ G, PecaO8 M G :=
  ATK.Conditional.YangMills.constructiveYM4D_iff_classical M

/-- As peças B7 e O8 do mesmo grupo coexistem: juntas dão a teoria quântica com lacuna para `G`. -/
theorem b7_o8_coexistem {M : ATK.Conditional.YangMills.YMModel} {G : M.Group}
    (h7 : PecaB7 M G) (h8 : PecaO8 M G) (hG : M.CompactSimple G) :
    ∃ μ, M.IsQuantumYM G (M.reconstruct μ) ∧ ∃ m, 0 < m ∧ M.GapAtLeast (M.reconstruct μ) m := by
  obtain ⟨μ, hOS, m, hm, hc⟩ := h8 hG
  exact ⟨μ, (h7 μ hOS).1, m, hm, (h7 μ hOS).2 m hc⟩

/-! ## P vs NP: decomposição por função característica rejeitada -/

/-- Só há uma função característica de `SAT`: a decomposição por `χ` tem uma peça só. -/
theorem pnp_chi_unica {χ₁ χ₂ : ATK.LigacaoPNP.Palavra → Bool}
    (h₁ : ∀ w, w ∈ ATK.ModeloPNP.SAT ↔ χ₁ w = true) (h₂ : ∀ w, w ∈ ATK.ModeloPNP.SAT ↔ χ₂ w = true) :
    χ₁ = χ₂ := by
  funext w
  cases hc : χ₁ w <;> cases hd : χ₂ w <;> simp_all

end ATK.Oraculo.Coexistencia
