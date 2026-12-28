import Mathlib

/-!
# Compressão das testemunhas nos 8 eixos (pedido de 27/12, "Formalizar no motor")

Eixos `Fin 8` (O1 RH, O2 Beal, O3 NS, O4 SAT ∉ P, O5 Hodge, O6 postos BSD, O7 BSD refinada, O8 YM 4D).
Uma regra `(A, j)` é uma implicação **certificada** `(∀ i ∈ A, Pᵢ) → Pⱼ`.

* `fecho R S`: o fecho de `S` pelas regras `R` (interseção dos conjuntos fechados que contêm `S`), decidível.
* `mu R`: menor número de testemunhas que gera os 8 eixos; `essenciais R` (`B_H`): eixos fora do fecho dos outros 7.
* **`essenciais_subset`**: todo gerador contém `B_H`; daí **`card_essenciais_le_mu`** e `mu_le_oito`:
  `|B_H| ≤ μ(H) ≤ 8`.
* **`compressao`**: se `K ⊆ fecho R {i₀}` (classe alcançável a partir de `i₀`), trocar `K` por `i₀` mantém o
  gerador; com `K` mutuamente alcançável de tamanho `k`, a redução é `k − 1`.
* **Instância de hoje** (`regrasCertificadas = []`: nenhuma implicação certificada entre os 8 produtores,
  extração do #338): `essenciais = univ`, `mu = 8` (`decide`). `mu` recalcula sozinho quando entrar regra nova.
-/

namespace ATK.Compressao8D

abbrev Eixo := Fin 8
abbrev Regra := Finset Eixo × Eixo

/-- `T` é fechado pelas regras. -/
def Fechado (R : List Regra) (T : Finset Eixo) : Prop := ∀ r ∈ R, r.1 ⊆ T → r.2 ∈ T

instance (R : List Regra) (T : Finset Eixo) : Decidable (Fechado R T) := by
  unfold Fechado; infer_instance

/-- O fecho: interseção de todos os fechados que contêm `S`. -/
def fecho (R : List Regra) (S : Finset Eixo) : Finset Eixo :=
  Finset.univ.filter fun i => ∀ T : Finset Eixo, S ⊆ T → Fechado R T → i ∈ T

theorem subset_fecho (R : List Regra) (S : Finset Eixo) : S ⊆ fecho R S := by
  intro i hi
  simp only [fecho, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun T hST _ => hST hi

theorem fecho_mono (R : List Regra) {S S' : Finset Eixo} (h : S ⊆ S') : fecho R S ⊆ fecho R S' := by
  intro i hi
  simp only [fecho, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun T hT hF => hi T (h.trans hT) hF

theorem fecho_fechado (R : List Regra) (S : Finset Eixo) : Fechado R (fecho R S) := by
  intro r hr hsub
  simp only [fecho, Finset.mem_filter, Finset.mem_univ, true_and]
  intro T hST hF
  refine hF r hr fun i hi => ?_
  have := hsub hi
  simp only [fecho, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this T hST hF

theorem fecho_min (R : List Regra) {S T : Finset Eixo} (hST : S ⊆ T) (hT : Fechado R T) :
    fecho R S ⊆ T := by
  intro i hi
  simp only [fecho, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi T hST hT

theorem fecho_fecho (R : List Regra) (S : Finset Eixo) : fecho R (fecho R S) = fecho R S :=
  le_antisymm (fecho_min R le_rfl (fecho_fechado R S)) (subset_fecho R _)

/-- `S` gera os 8 eixos. -/
def Gera (R : List Regra) (S : Finset Eixo) : Prop := fecho R S = Finset.univ

instance (R : List Regra) (S : Finset Eixo) : Decidable (Gera R S) := by
  unfold Gera; infer_instance

/-- `B_H`: os eixos que os outros sete não produzem. -/
def essenciais (R : List Regra) : Finset Eixo :=
  Finset.univ.filter fun i => i ∉ fecho R (Finset.univ.erase i)

/-- **Todo gerador contém `B_H`.** -/
theorem essenciais_subset (R : List Regra) {S : Finset Eixo} (hS : Gera R S) : essenciais R ⊆ S := by
  intro i hi
  simp only [essenciais, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra hiS
  apply hi
  have hsub : S ⊆ Finset.univ.erase i := fun j hj => Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hj), Finset.mem_univ _⟩
  have := fecho_mono R hsub
  rw [hS] at this
  exact this (Finset.mem_univ i)

theorem gera_univ (R : List Regra) : Gera R Finset.univ :=
  Finset.eq_univ_of_forall fun i => subset_fecho R _ (Finset.mem_univ i)

/-- `μ(H)`: o menor tamanho de um gerador (busca finita em `2⁸` subconjuntos). -/
def mu (R : List Regra) : ℕ :=
  ((Finset.univ : Finset (Finset Eixo)).filter (Gera R)).inf' ⟨Finset.univ, by simp [gera_univ]⟩ Finset.card

theorem mu_le (R : List Regra) {S : Finset Eixo} (hS : Gera R S) : mu R ≤ S.card :=
  Finset.inf'_le _ (by simp [hS])

theorem existe_gerador_mu (R : List Regra) : ∃ S, Gera R S ∧ S.card = mu R := by
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Finset Eixo)).filter (Gera R))
    ⟨Finset.univ, by simp [gera_univ]⟩ Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, h.symm⟩

/-- **`|B_H| ≤ μ(H)`.** -/
theorem card_essenciais_le_mu (R : List Regra) : (essenciais R).card ≤ mu R := by
  obtain ⟨S, hS, h⟩ := existe_gerador_mu R
  rw [← h]
  exact Finset.card_le_card (essenciais_subset R hS)

/-- **`μ(H) ≤ 8`.** -/
theorem mu_le_oito (R : List Regra) : mu R ≤ 8 := by
  have := mu_le R (gera_univ R)
  simpa using this

/-- **Compressão**: se `K ⊆ fecho {i₀}`, trocar `K` por `i₀` num gerador mantém a geração. -/
theorem compressao (R : List Regra) {S K : Finset Eixo} {i₀ : Eixo} (hS : Gera R S)
    (hK : K ⊆ fecho R {i₀}) : Gera R (insert i₀ (S \ K)) := by
  unfold Gera at hS ⊢
  refine Finset.eq_univ_of_forall fun i => ?_
  have h1 : S ⊆ fecho R (insert i₀ (S \ K)) := by
    intro j hj
    by_cases hjK : j ∈ K
    · exact fecho_mono R (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) (hK hjK)
    · exact subset_fecho R _ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hj, hjK⟩))
  have h2 := fecho_mono R h1
  rw [fecho_fecho, hS] at h2
  exact h2 (Finset.mem_univ i)

/-- **`Δ = k − 1`**: com `K ⊆ S`, `K ⊆ fecho {i₀}` e `i₀ ∈ K`, há gerador com `|S| − (|K| − 1)` testemunhas. -/
theorem reducao (R : List Regra) {S K : Finset Eixo} {i₀ : Eixo} (hS : Gera R S) (hKS : K ⊆ S)
    (hi : i₀ ∈ K) (hK : K ⊆ fecho R {i₀}) : mu R ≤ S.card - (K.card - 1) := by
  have hg := compressao R hS hK
  refine (mu_le R hg).trans ?_
  have hcard : (insert i₀ (S \ K)).card = (S \ K).card + 1 :=
    Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 hi)
  rw [hcard, Finset.card_sdiff_of_subset hKS]
  have := Finset.card_le_card hKS
  have := Finset.card_pos.mpr ⟨i₀, hi⟩
  omega

/-! ## Instância de hoje -/

/-- As implicações certificadas entre os 8 produtores no repo (27/12): nenhuma. Entra aqui cada elo novo,
com o nome do teorema do kernel que o prova. -/
def regrasCertificadas : List Regra := []

theorem fecho_vazio (S : Finset Eixo) : fecho [] S = S :=
  le_antisymm (fecho_min [] le_rfl (fun r hr => by simp at hr)) (subset_fecho [] S)

theorem essenciais_hoje : essenciais regrasCertificadas = Finset.univ := by
  refine Finset.eq_univ_of_forall fun i => ?_
  simp only [essenciais, regrasCertificadas, fecho_vazio, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true]

theorem mu_hoje : mu regrasCertificadas = 8 := by
  refine le_antisymm (mu_le_oito _) ?_
  have := card_essenciais_le_mu regrasCertificadas
  rwa [essenciais_hoje, Finset.card_univ, Fintype.card_fin] at this

end ATK.Compressao8D

#print axioms ATK.Compressao8D.card_essenciais_le_mu
#print axioms ATK.Compressao8D.mu_le_oito
#print axioms ATK.Compressao8D.reducao
#print axioms ATK.Compressao8D.essenciais_hoje
#print axioms ATK.Compressao8D.mu_hoje
