import Mathlib.Data.Fintype.Prod
import Mathlib.Order.WellFounded
import Mathlib.Logic.Relation

/-!
# Operador de fechamento dual simultâneo

Formalização genérica, em `n` proposições `P₀, …, P_{n-1}` (instanciável em `n = 8`), do
operador

  Γ_{m+1} = Γ_m ∪ F_H(Γ_m) ∪ R_H(Γ_m)

sobre literais `pos i` (Pᵢ) e `neg i` (¬Pᵢ), com regras de Horn `h : ⋀_{j ∈ S} Pⱼ → Pᵢ`.

* `F` (propagação positiva, *modus ponens*): se todas as hipóteses de `h` estão em `Γ`,
  produz `pos h.concl`.
* `R` (propagação negativa, *modus tollens*): se `neg h.concl ∈ Γ` e todas as hipóteses
  de `h` exceto `k` estão em `Γ`, produz `neg k`.

Teoremas (nomes no namespace `ATK.FechamentoDual`):

1. validade: `passo_valido`, `iter_valido`, `consequencia_semantica`;
2. consistência: `iter_consistente`, `pontoFixo_consistente`;
3. convergência: `convergencia`, `convergencia_consistente`, `estavel_depois`,
   `pontoFixo_estavel`;
4. não circularidade: `usado_nasc_lt`, `usado_bemFundado`, `nao_circular`,
   `justifica_usado`;
5. menor ponto fixo: `pontoFixo_minimo`, `pontoFixo_isLeast`;
6. fechamento dos eixos: `fechamento_eixos`, `fechamento_eixos_oito`;
7. compressão: fecho positivo `C`, `mu` (μ(H)), `essenciais` (B_H), `essenciais_sub`,
   `card_essenciais_le_mu`, `compressao`, `gera_de_representantes`, `mu_vazio`;
   completude positiva de Horn: `C_completo`, `C_modelo`, `contramodelo`.

Escopo: este módulo é infraestrutura do compositor. Ele só diz que um literal é *alcançável*
a partir de `Γ₀` e `H`; não produz nenhuma testemunha nem nenhuma regra de nenhum problema.
`aberto_estavel` mostra que o operador pode estabilizar sem decidir eixo algum.
-/

namespace ATK.FechamentoDual

open Finset

open scoped Classical

/-- Literal sobre o eixo `i : Fin n`: `(i, true)` é `Pᵢ`, `(i, false)` é `¬Pᵢ`. -/
abbrev Lit (n : ℕ) := Fin n × Bool

variable {n : ℕ}

/-- O literal positivo `Pᵢ`. -/
abbrev pos (i : Fin n) : Lit n := (i, true)

/-- O literal negativo `¬Pᵢ`. -/
abbrev neg (i : Fin n) : Lit n := (i, false)

/-- Regra de Horn `⋀_{j ∈ hyp} Pⱼ → P_concl`. -/
structure Regra (n : ℕ) where
  hyp : Finset (Fin n)
  concl : Fin n

/-- Verdade de um literal numa valoração `v : Fin n → Prop`. -/
def Verd (v : Fin n → Prop) (l : Lit n) : Prop :=
  if l.2 then v l.1 else ¬ v l.1

@[simp] theorem verd_pos (v : Fin n → Prop) (i : Fin n) : Verd v (pos i) ↔ v i := by
  simp [Verd]

@[simp] theorem verd_neg (v : Fin n → Prop) (i : Fin n) : Verd v (neg i) ↔ ¬ v i := by
  simp [Verd]

/-- Uma regra é válida em `v`. -/
def Regra.Valida (v : Fin n → Prop) (h : Regra n) : Prop :=
  (∀ j ∈ h.hyp, v j) → v h.concl

/-- `v` é modelo das testemunhas `Γ₀` e das regras `H`. -/
def Modelo (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) (v : Fin n → Prop) : Prop :=
  (∀ l ∈ Γ₀, Verd v l) ∧ ∀ h ∈ H, h.Valida v

/-- Propagação positiva `F_H(Γ)`. -/
noncomputable def F (H : Set (Regra n)) (Γ : Finset (Lit n)) : Finset (Lit n) :=
  univ.filter fun l => ∃ h ∈ H, l = pos h.concl ∧ ∀ j ∈ h.hyp, pos j ∈ Γ

/-- Propagação negativa `R_H(Γ)`. -/
noncomputable def R (H : Set (Regra n)) (Γ : Finset (Lit n)) : Finset (Lit n) :=
  univ.filter fun l => ∃ h ∈ H, ∃ k ∈ h.hyp,
    l = neg k ∧ neg h.concl ∈ Γ ∧ ∀ j ∈ h.hyp, j ≠ k → pos j ∈ Γ

/-- Um passo do operador simultâneo. -/
noncomputable def passo (H : Set (Regra n)) (Γ : Finset (Lit n)) : Finset (Lit n) :=
  Γ ∪ F H Γ ∪ R H Γ

/-- A sequência `Γ₀, Γ₁, …`. -/
noncomputable def iter (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) : ℕ → Finset (Lit n)
  | 0 => Γ₀
  | m + 1 => passo H (iter H Γ₀ m)

@[simp] theorem iter_zero (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) : iter H Γ₀ 0 = Γ₀ := rfl

@[simp] theorem iter_succ (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) (m : ℕ) :
    iter H Γ₀ (m + 1) = passo H (iter H Γ₀ m) := rfl

theorem mem_F {H : Set (Regra n)} {Γ : Finset (Lit n)} {l : Lit n} :
    l ∈ F H Γ ↔ ∃ h ∈ H, l = pos h.concl ∧ ∀ j ∈ h.hyp, pos j ∈ Γ := by
  simp [F]

theorem mem_R {H : Set (Regra n)} {Γ : Finset (Lit n)} {l : Lit n} :
    l ∈ R H Γ ↔ ∃ h ∈ H, ∃ k ∈ h.hyp,
      l = neg k ∧ neg h.concl ∈ Γ ∧ ∀ j ∈ h.hyp, j ≠ k → pos j ∈ Γ := by
  simp [R]

theorem mem_passo {H : Set (Regra n)} {Γ : Finset (Lit n)} {l : Lit n} :
    l ∈ passo H Γ ↔ l ∈ Γ ∨ l ∈ F H Γ ∨ l ∈ R H Γ := by
  simp [passo]

theorem sub_passo (H : Set (Regra n)) (Γ : Finset (Lit n)) : Γ ⊆ passo H Γ := fun _ hl =>
  mem_passo.2 (Or.inl hl)

/-- Monotonicidade do operador. -/
theorem passo_mono (H : Set (Regra n)) {Γ Δ : Finset (Lit n)} (hΓΔ : Γ ⊆ Δ) :
    passo H Γ ⊆ passo H Δ := by
  intro l hl
  rcases mem_passo.1 hl with h | h | h
  · exact mem_passo.2 (Or.inl (hΓΔ h))
  · obtain ⟨r, hr, rfl, hyp⟩ := mem_F.1 h
    exact mem_passo.2 (Or.inr (Or.inl (mem_F.2 ⟨r, hr, rfl, fun j hj => hΓΔ (hyp j hj)⟩)))
  · obtain ⟨r, hr, k, hk, rfl, hc, hyp⟩ := mem_R.1 h
    exact mem_passo.2 (Or.inr (Or.inr (mem_R.2
      ⟨r, hr, k, hk, rfl, hΓΔ hc, fun j hj hjk => hΓΔ (hyp j hj hjk)⟩)))

theorem iter_mono_succ (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) (m : ℕ) :
    iter H Γ₀ m ⊆ iter H Γ₀ (m + 1) := sub_passo H _

theorem iter_mono (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) {a b : ℕ} (hab : a ≤ b) :
    iter H Γ₀ a ⊆ iter H Γ₀ b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (iter_mono_succ H Γ₀ _)

theorem sub_iter (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) (m : ℕ) : Γ₀ ⊆ iter H Γ₀ m :=
  iter_mono H Γ₀ (Nat.zero_le m)

/-! ## 1. Validade -/

/-- As duas propagações preservam a verdade numa valoração em que as regras valem. -/
theorem passo_valido {H : Set (Regra n)} {Γ : Finset (Lit n)} {v : Fin n → Prop}
    (hΓ : ∀ l ∈ Γ, Verd v l) (hH : ∀ h ∈ H, h.Valida v) : ∀ l ∈ passo H Γ, Verd v l := by
  intro l hl
  rcases mem_passo.1 hl with h | h | h
  · exact hΓ l h
  · -- modus ponens
    obtain ⟨r, hr, rfl, hyp⟩ := mem_F.1 h
    exact (verd_pos v _).2 (hH r hr fun j hj => (verd_pos v j).1 (hΓ _ (hyp j hj)))
  · -- modus tollens
    obtain ⟨r, hr, k, hk, rfl, hc, hyp⟩ := mem_R.1 h
    refine (verd_neg v k).2 fun hvk => ?_
    have hall : ∀ j ∈ r.hyp, v j := fun j hj => by
      by_cases hjk : j = k
      · exact hjk ▸ hvk
      · exact (verd_pos v j).1 (hΓ _ (hyp j hj hjk))
    exact (verd_neg v _).1 (hΓ _ hc) (hH r hr hall)

theorem iter_valido {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {v : Fin n → Prop}
    (hv : Modelo H Γ₀ v) : ∀ m, ∀ l ∈ iter H Γ₀ m, Verd v l := by
  intro m
  induction m with
  | zero => exact hv.1
  | succ m ih => exact passo_valido ih hv.2

/-- Todo literal produzido é consequência semântica de `Γ₀` e `H`. -/
theorem consequencia_semantica {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {m : ℕ}
    {l : Lit n} (hl : l ∈ iter H Γ₀ m) : ∀ v, Modelo H Γ₀ v → Verd v l :=
  fun _ hv => iter_valido hv m l hl

/-! ## 2. Consistência -/

/-- Um conjunto de literais sem `Pᵢ` e `¬Pᵢ` simultâneos. -/
def Consistente (Γ : Finset (Lit n)) : Prop := ∀ i, ¬ (pos i ∈ Γ ∧ neg i ∈ Γ)

/-- Se `Γ₀` e `H` têm um modelo comum, nenhuma rodada contém `Pᵢ` e `¬Pᵢ`. -/
theorem iter_consistente {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {v : Fin n → Prop}
    (hv : Modelo H Γ₀ v) (m : ℕ) : Consistente (iter H Γ₀ m) := by
  rintro i ⟨hp, hn⟩
  exact (verd_neg v i).1 (iter_valido hv m _ hn) ((verd_pos v i).1 (iter_valido hv m _ hp))

/-- Num conjunto consistente cada eixo tem no máximo um literal. -/
theorem card_le_of_consistente {Γ : Finset (Lit n)} (hΓ : Consistente Γ) : #Γ ≤ n := by
  have hinj : Set.InjOn (fun l : Lit n => l.1) Γ := by
    rintro ⟨i, b⟩ hl ⟨i', b'⟩ hl' (rfl : i = i')
    cases b <;> cases b'
    · rfl
    · exact (hΓ i ⟨hl', hl⟩).elim
    · exact (hΓ i ⟨hl, hl'⟩).elim
    · rfl
  simpa using card_le_card_of_injOn (fun l : Lit n => l.1) (fun _ _ => mem_univ _) hinj

/-! ## 3. Convergência -/

theorem card_lit : Fintype.card (Lit n) = 2 * n := by
  simp [Lit, mul_comm]

theorem card_le_dois (Γ : Finset (Lit n)) : #Γ ≤ 2 * n :=
  card_lit (n := n) ▸ card_le_univ Γ

/-- Enquanto não estabiliza, cada rodada acrescenta ao menos um literal. -/
theorem card_iter_ge {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} :
    ∀ M, (∀ m < M, iter H Γ₀ (m + 1) ≠ iter H Γ₀ m) → #Γ₀ + M ≤ #(iter H Γ₀ M)
  | 0, _ => le_rfl
  | M + 1, hne => by
    have ih := card_iter_ge M fun m hm => hne m (Nat.lt_succ_of_lt hm)
    have hss : iter H Γ₀ M ⊂ iter H Γ₀ (M + 1) :=
      Finset.ssubset_iff_subset_ne.2 ⟨iter_mono_succ H Γ₀ M, (hne M (Nat.lt_succ_self M)).symm⟩
    have := card_lt_card hss
    omega

/-- Se a cota `#Γ_m ≤ B` vale em toda rodada, o operador estabiliza em `N ≤ B - #Γ₀`. -/
theorem convergencia_de_cota {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {B : ℕ}
    (hB : ∀ m, #(iter H Γ₀ m) ≤ B) :
    ∃ N, N + #Γ₀ ≤ B ∧ iter H Γ₀ (N + 1) = iter H Γ₀ N := by
  by_contra hcon
  push Not at hcon
  have h0 : #Γ₀ ≤ B := by simpa using hB 0
  have hne : ∀ m < B - #Γ₀ + 1, iter H Γ₀ (m + 1) ≠ iter H Γ₀ m :=
    fun m hm => hcon m (by omega)
  have := card_iter_ge (B - #Γ₀ + 1) hne
  have := hB (B - #Γ₀ + 1)
  omega

/-- Convergência finita: estabiliza em `N ≤ 2n - #Γ₀` (16 literais para `n = 8`). -/
theorem convergencia (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) :
    ∃ N, N + #Γ₀ ≤ 2 * n ∧ iter H Γ₀ (N + 1) = iter H Γ₀ N :=
  convergencia_de_cota fun _ => card_le_dois _

/-- Sob um modelo comum, estabiliza em `N ≤ n - #Γ₀` (no máximo 8 para `n = 8`). -/
theorem convergencia_consistente {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {v : Fin n → Prop}
    (hv : Modelo H Γ₀ v) : ∃ N, N + #Γ₀ ≤ n ∧ iter H Γ₀ (N + 1) = iter H Γ₀ N :=
  convergencia_de_cota fun m => card_le_of_consistente (iter_consistente hv m)

/-- Uma vez estável, a sequência não muda mais. -/
theorem estavel_depois {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {N : ℕ}
    (hN : iter H Γ₀ (N + 1) = iter H Γ₀ N) : ∀ k, iter H Γ₀ (N + k) = iter H Γ₀ N
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, iter_succ, estavel_depois hN k, ← iter_succ, hN]

theorem estavel_de_le {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {N M : ℕ}
    (hN : iter H Γ₀ (N + 1) = iter H Γ₀ N) (hNM : N ≤ M) : iter H Γ₀ M = iter H Γ₀ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  exact estavel_depois hN k

/-- O estado estabilizado `Γ*` (qualquer rodada `≥ 2n` serve). -/
noncomputable def pontoFixo (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) : Finset (Lit n) :=
  iter H Γ₀ (2 * n)

theorem pontoFixo_eq_iter {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {m : ℕ} (hm : 2 * n ≤ m) :
    iter H Γ₀ m = pontoFixo H Γ₀ := by
  obtain ⟨N, hNb, hN⟩ := convergencia H Γ₀
  rw [pontoFixo, estavel_de_le hN (show N ≤ m by omega), estavel_de_le hN (show N ≤ 2 * n by omega)]

theorem pontoFixo_estavel (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) :
    passo H (pontoFixo H Γ₀) = pontoFixo H Γ₀ := by
  rw [pontoFixo, ← iter_succ]
  exact pontoFixo_eq_iter (by omega)

theorem mem_pontoFixo {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {l : Lit n} :
    l ∈ pontoFixo H Γ₀ ↔ ∃ m, l ∈ iter H Γ₀ m := by
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨m, hm⟩
    rcases le_total m (2 * n) with h | h
    · exact iter_mono H Γ₀ h hm
    · rwa [← pontoFixo_eq_iter h]

theorem pontoFixo_consistente {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {v : Fin n → Prop}
    (hv : Modelo H Γ₀ v) : Consistente (pontoFixo H Γ₀) :=
  iter_consistente hv _

/-! ## 5. Menor ponto fixo -/

/-- `C` é fechado pelas duas propagações. -/
def Fechado (H : Set (Regra n)) (C : Finset (Lit n)) : Prop := passo H C ⊆ C

theorem pontoFixo_fechado (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) :
    Fechado H (pontoFixo H Γ₀) := (pontoFixo_estavel H Γ₀).le

theorem iter_sub_fechado {H : Set (Regra n)} {Γ₀ C : Finset (Lit n)} (h0 : Γ₀ ⊆ C)
    (hC : Fechado H C) : ∀ m, iter H Γ₀ m ⊆ C
  | 0 => h0
  | m + 1 => (passo_mono H (iter_sub_fechado h0 hC m)).trans hC

/-- `Γ*` está contido em todo conjunto fechado que contém `Γ₀`. -/
theorem pontoFixo_minimo {H : Set (Regra n)} {Γ₀ C : Finset (Lit n)} (h0 : Γ₀ ⊆ C)
    (hC : Fechado H C) : pontoFixo H Γ₀ ⊆ C :=
  iter_sub_fechado h0 hC _

/-- `Γ*` é o menor conjunto fechado que contém `Γ₀`. -/
theorem pontoFixo_isLeast (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) :
    IsLeast {C | Γ₀ ⊆ C ∧ Fechado H C} (pontoFixo H Γ₀) :=
  ⟨⟨sub_iter H Γ₀ _, pontoFixo_fechado H Γ₀⟩, fun _ hC => pontoFixo_minimo hC.1 hC.2⟩

/-! ## 4. Não circularidade -/

/-- `ps` é o conjunto de premissas de uma aplicação de regra de `H` que produz `l`. -/
def Justifica (H : Set (Regra n)) (l : Lit n) (ps : Finset (Lit n)) : Prop :=
  ∃ h ∈ H, (l = pos h.concl ∧ ps = h.hyp.image pos) ∨
    ∃ k ∈ h.hyp, l = neg k ∧ ps = insert (neg h.concl) ((h.hyp.erase k).image pos)

/-- Cada justificativa é localmente válida (modus ponens ou modus tollens). -/
theorem justifica_valida {H : Set (Regra n)} {l : Lit n} {ps : Finset (Lit n)}
    {v : Fin n → Prop} (hj : Justifica H l ps) (hH : ∀ h ∈ H, h.Valida v)
    (hps : ∀ p ∈ ps, Verd v p) : Verd v l := by
  have hpasso := passo_valido (Γ := ps) hps hH l
  apply hpasso
  obtain ⟨r, hr, ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩⟩ := hj
  · exact mem_passo.2 (Or.inr (Or.inl (mem_F.2 ⟨r, hr, rfl, fun j hj =>
      mem_image_of_mem _ hj⟩)))
  · exact mem_passo.2 (Or.inr (Or.inr (mem_R.2 ⟨r, hr, k, hk, rfl, mem_insert_self _ _,
      fun j hj hjk => mem_insert_of_mem (mem_image_of_mem _ (mem_erase.2 ⟨hjk, hj⟩))⟩)))

theorem justifica_de_novo {H : Set (Regra n)} {Γ : Finset (Lit n)} {l : Lit n}
    (hl : l ∈ F H Γ ∨ l ∈ R H Γ) : ∃ ps, Justifica H l ps ∧ ps ⊆ Γ := by
  rcases hl with h | h
  · obtain ⟨r, hr, rfl, hyp⟩ := mem_F.1 h
    refine ⟨r.hyp.image pos, ⟨r, hr, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
    exact hyp j hj
  · obtain ⟨r, hr, k, hk, rfl, hc, hyp⟩ := mem_R.1 h
    refine ⟨insert (neg r.concl) ((r.hyp.erase k).image pos),
      ⟨r, hr, Or.inr ⟨k, hk, rfl, rfl⟩⟩, ?_⟩
    intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact hc
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
      obtain ⟨hjk, hj⟩ := mem_erase.1 hj
      exact hyp j hj hjk

/-- Ordem de nascimento `τ(l) = min {m | l ∈ Γ_m}` (0 fora de `Γ*`). -/
noncomputable def nasc (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) (l : Lit n) : ℕ :=
  if h : ∃ m, l ∈ iter H Γ₀ m then Nat.find h else 0

theorem mem_iter_nasc {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {l : Lit n}
    (hl : l ∈ pontoFixo H Γ₀) : l ∈ iter H Γ₀ (nasc H Γ₀ l) := by
  have h := mem_pontoFixo.1 hl
  rw [nasc, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec h

theorem nasc_le {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {l : Lit n} {m : ℕ}
    (hl : l ∈ iter H Γ₀ m) : nasc H Γ₀ l ≤ m := by
  have h : ∃ m, l ∈ iter H Γ₀ m := ⟨m, hl⟩
  rw [nasc, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_min' h hl

theorem nasc_eq_zero_iff {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {l : Lit n}
    (hl : l ∈ pontoFixo H Γ₀) : nasc H Γ₀ l = 0 ↔ l ∈ Γ₀ := by
  constructor
  · intro h0
    simpa [h0] using mem_iter_nasc hl
  · intro h
    exact Nat.le_zero.1 (nasc_le (m := 0) h)

/-- Um literal novo (nascido na rodada `m + 1`) tem justificativa com premissas em `Γ_m`. -/
theorem existe_justificativa {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {l : Lit n}
    (hl : l ∈ pontoFixo H Γ₀) (hpos : 0 < nasc H Γ₀ l) :
    ∃ ps, Justifica H l ps ∧ ps ⊆ iter H Γ₀ (nasc H Γ₀ l - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, nasc H Γ₀ l = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hin := mem_iter_nasc hl
  rw [hm, iter_succ] at hin
  have hnot : l ∉ iter H Γ₀ m := fun h => by
    have := nasc_le h
    omega
  rw [hm, Nat.add_sub_cancel]
  rcases mem_passo.1 hin with h | h
  · exact (hnot h).elim
  · exact justifica_de_novo h

/-- A justificativa escolhida para cada literal de `Γ*` nascido depois de `Γ₀`. -/
noncomputable def just (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) (l : Lit n) :
    Finset (Lit n) :=
  if h : ∃ ps, Justifica H l ps ∧ ps ⊆ iter H Γ₀ (nasc H Γ₀ l - 1) then h.choose else ∅

/-- Dependência efetivamente usada: `a` é premissa da derivação selecionada de `b`. -/
def Usado (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) (a b : Lit n) : Prop :=
  b ∈ pontoFixo H Γ₀ ∧ 0 < nasc H Γ₀ b ∧ a ∈ just H Γ₀ b

/-- A derivação selecionada de cada literal novo é uma aplicação de regra de `H`. -/
theorem justifica_usado {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {l : Lit n}
    (hl : l ∈ pontoFixo H Γ₀) (hpos : 0 < nasc H Γ₀ l) :
    Justifica H l (just H Γ₀ l) ∧ just H Γ₀ l ⊆ iter H Γ₀ (nasc H Γ₀ l - 1) := by
  have h := existe_justificativa hl hpos
  rw [just, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- A ordem de nascimento cresce estritamente ao longo de toda dependência usada. -/
theorem usado_nasc_lt {H : Set (Regra n)} {Γ₀ : Finset (Lit n)} {a b : Lit n}
    (hab : Usado H Γ₀ a b) : a ∈ pontoFixo H Γ₀ ∧ nasc H Γ₀ a < nasc H Γ₀ b := by
  obtain ⟨hb, hpos, ha⟩ := hab
  have hsub := (justifica_usado hb hpos).2 ha
  refine ⟨mem_pontoFixo.2 ⟨_, hsub⟩, ?_⟩
  have := nasc_le hsub
  omega

theorem usado_bemFundado (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) :
    WellFounded (Usado H Γ₀) :=
  Subrelation.wf (fun hab => (usado_nasc_lt hab).2) (InvImage.wf (nasc H Γ₀) wellFounded_lt)

/-- Não circularidade: o grafo das derivações selecionadas não tem ciclo, mesmo que o grafo
abstrato das regras `H` tenha. -/
theorem nao_circular (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) (a : Lit n) :
    ¬ Relation.TransGen (Usado H Γ₀) a a := by
  intro h
  have key : ∀ {x y}, Relation.TransGen (Usado H Γ₀) x y → nasc H Γ₀ x < nasc H Γ₀ y := by
    intro x y hxy
    induction hxy with
    | single h => exact (usado_nasc_lt h).2
    | tail _ h ih => exact ih.trans (usado_nasc_lt h).2
  exact lt_irrefl _ (key h)

/-! ## 6. Condição de fechamento dos eixos -/

/-- `𝓕ₙ`: todos os eixos certificados positivamente em `Γ*`. -/
def FechamentoEixos (H : Set (Regra n)) (Γ₀ : Finset (Lit n)) : Prop :=
  ∀ i, pos i ∈ pontoFixo H Γ₀

/-- Se `𝓕ₙ` vale, `P₀ ∧ ⋯ ∧ P_{n-1}` vale em toda valoração modelo de `Γ₀` e `H`. -/
theorem fechamento_eixos {H : Set (Regra n)} {Γ₀ : Finset (Lit n)}
    (hF : FechamentoEixos H Γ₀) : ∀ v, Modelo H Γ₀ v → ∀ i, v i :=
  fun v hv i => (verd_pos v i).1 (iter_valido hv _ _ (hF i))

/-- Instância em 8 eixos. -/
theorem fechamento_eixos_oito {H : Set (Regra 8)} {Γ₀ : Finset (Lit 8)}
    (hF : FechamentoEixos H Γ₀) : ∀ v, Modelo H Γ₀ v → ∀ i : Fin 8, v i :=
  fechamento_eixos hF

/-- Sob um modelo comum, em 8 eixos o operador estabiliza em no máximo 8 rodadas. -/
theorem convergencia_oito {H : Set (Regra 8)} {Γ₀ : Finset (Lit 8)} {v : Fin 8 → Prop}
    (hv : Modelo H Γ₀ v) : ∃ N ≤ 8, iter H Γ₀ (N + 1) = iter H Γ₀ N := by
  obtain ⟨N, hN, h⟩ := convergencia_consistente hv
  exact ⟨N, by omega, h⟩

/-- A convergência não decide nada por si: sem testemunhas nem regras, `Γ*` é vazio e
nenhum eixo fecha. -/
theorem aberto_estavel (hn : 0 < n) : ¬ FechamentoEixos (n := n) ∅ ∅ := by
  intro hF
  have hvazio : ∀ m, iter (n := n) ∅ ∅ m = ∅ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iter_succ, ih]
      ext l
      simp [mem_passo, mem_F, mem_R]
  have := hF ⟨0, hn⟩
  rw [pontoFixo, hvazio] at this
  simp at this

/-! ## 7. Compressão e produtores essenciais

Fecho positivo `C_H(S)` de um conjunto `S` de eixos, número mínimo de geradores
`μ(H) = min {#S | C_H(S) = E}`, produtores essenciais `B_H = {i | i ∉ C_H(E ∖ {i})}` e
compressão por classes de equivalência (alcance mútuo). Nada aqui instancia `H` com elos
entre obrigações reais: com `H = ∅` tem-se `μ = n` e `B_H = E` (`mu_vazio`, `essenciais_vazio`).
-/

theorem pontoFixo_mono_base (H : Set (Regra n)) {Γ Δ : Finset (Lit n)} (h : Γ ⊆ Δ) :
    pontoFixo H Γ ⊆ pontoFixo H Δ :=
  pontoFixo_minimo (h.trans (sub_iter H Δ _)) (pontoFixo_fechado H Δ)

/-- Fecho positivo `C_H(S)`. -/
noncomputable def C (H : Set (Regra n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => pos i ∈ pontoFixo H (S.image pos)

theorem mem_C {H : Set (Regra n)} {S : Finset (Fin n)} {i : Fin n} :
    i ∈ C H S ↔ pos i ∈ pontoFixo H (S.image pos) := by
  simp [C]

theorem sub_C (H : Set (Regra n)) (S : Finset (Fin n)) : S ⊆ C H S := fun _ hi =>
  mem_C.2 (sub_iter H _ _ (mem_image_of_mem pos hi))

/-- Se `S ⊆ C_H(T)` então `C_H(S) ⊆ C_H(T)`. -/
theorem C_sub_C {H : Set (Regra n)} {S T : Finset (Fin n)} (h : S ⊆ C H T) :
    C H S ⊆ C H T := by
  have hsub : S.image pos ⊆ pontoFixo H (T.image pos) := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    exact mem_C.1 (h hi)
  have := pontoFixo_minimo hsub (pontoFixo_fechado H _)
  exact fun i hi => mem_C.2 (this (mem_C.1 hi))

theorem C_mono (H : Set (Regra n)) {S T : Finset (Fin n)} (h : S ⊆ T) : C H S ⊆ C H T :=
  C_sub_C (h.trans (sub_C H T))

theorem C_idem (H : Set (Regra n)) (S : Finset (Fin n)) : C H (C H S) = C H S :=
  (C_sub_C le_rfl).antisymm (sub_C H _)

/-- `S` gera todos os eixos. -/
def Gera (H : Set (Regra n)) (S : Finset (Fin n)) : Prop := C H S = univ

theorem gera_univ (H : Set (Regra n)) : Gera H (univ : Finset (Fin n)) :=
  eq_univ_of_forall fun i => sub_C H univ (mem_univ i)

theorem existe_gerador (H : Set (Regra n)) : ∃ k, ∃ S : Finset (Fin n), #S = k ∧ Gera H S :=
  ⟨_, univ, rfl, gera_univ H⟩

/-- `μ(H)`: o menor tamanho de um conjunto gerador. -/
noncomputable def mu (H : Set (Regra n)) : ℕ := Nat.find (existe_gerador H)

theorem mu_atingido (H : Set (Regra n)) : ∃ S : Finset (Fin n), #S = mu H ∧ Gera H S :=
  Nat.find_spec (existe_gerador H)

theorem mu_le {H : Set (Regra n)} {S : Finset (Fin n)} (hS : Gera H S) : mu H ≤ #S :=
  Nat.find_min' (existe_gerador H) ⟨S, rfl, hS⟩

theorem mu_le_n (H : Set (Regra n)) : mu H ≤ n := by
  simpa using mu_le (gera_univ H)

/-- `B_H`: eixos que nenhuma combinação dos demais produz. -/
noncomputable def essenciais (H : Set (Regra n)) : Finset (Fin n) :=
  univ.filter fun i => i ∉ C H (univ.erase i)

/-- Todo conjunto gerador contém os produtores essenciais. -/
theorem essenciais_sub {H : Set (Regra n)} {S : Finset (Fin n)} (hS : Gera H S) :
    essenciais H ⊆ S := by
  intro i hi
  have hi' : i ∉ C H (univ.erase i) := (mem_filter.1 hi).2
  by_contra hiS
  have hsub : S ⊆ univ.erase i := fun j hj =>
    mem_erase.2 ⟨fun hji => hiS (hji ▸ hj), mem_univ j⟩
  have : i ∈ C H S := by rw [hS]; exact mem_univ i
  exact hi' (C_mono H hsub this)

/-- `|B_H| ≤ μ(H) ≤ n`. -/
theorem card_essenciais_le_mu (H : Set (Regra n)) : #(essenciais H) ≤ mu H ∧ mu H ≤ n := by
  obtain ⟨S, hS, hg⟩ := mu_atingido H
  exact ⟨hS ▸ card_le_card (essenciais_sub hg), mu_le_n H⟩

/-- Compressão por equivalência: se todo eixo da classe `K ⊆ S` é alcançável a partir de
um eixo `k` (em geral `k ∈ K`), então `(S ∖ K) ∪ {k}` também gera, com `#K - 1` geradores a menos. -/
theorem compressao {H : Set (Regra n)} {S K : Finset (Fin n)} {k : Fin n}
    (hS : Gera H S) (hKS : K ⊆ S) (hK : ∀ j ∈ K, j ∈ C H {k}) :
    Gera H (S \ K ∪ {k}) ∧ #(S \ K ∪ {k}) + #K ≤ #S + 1 := by
  have hkS' : C H {k} ⊆ C H (S \ K ∪ {k}) := C_mono H subset_union_right
  have hSS' : S ⊆ C H (S \ K ∪ {k}) := by
    intro s hs
    by_cases hsK : s ∈ K
    · exact hkS' (hK s hsK)
    · exact sub_C H _ (mem_union_left _ (mem_sdiff.2 ⟨hs, hsK⟩))
  refine ⟨?_, ?_⟩
  · apply eq_univ_of_forall
    intro i
    have : i ∈ C H S := by rw [hS]; exact mem_univ i
    exact C_sub_C hSS' this
  · have h1 := card_union_le (S \ K) {k}
    have h2 := card_sdiff_add_card_eq_card hKS
    simp only [card_singleton] at h1
    omega

/-- Uma testemunha por classe basta: se cada eixo é alcançável a partir de algum elemento
de `S`, então `S` gera. -/
theorem gera_de_representantes {H : Set (Regra n)} {S : Finset (Fin n)}
    (h : ∀ i, ∃ s ∈ S, i ∈ C H {s}) : Gera H S := by
  apply eq_univ_of_forall
  intro i
  obtain ⟨s, hs, hi⟩ := h i
  exact C_mono H (singleton_subset_iff.2 hs) hi

/-- Equivalência demonstrada `Pᵢ ⇔ Pⱼ`: alcance mútuo pelo fecho. -/
def Equivalentes (H : Set (Regra n)) (i j : Fin n) : Prop := j ∈ C H {i} ∧ i ∈ C H {j}

theorem equivalentes_trans {H : Set (Regra n)} {i j k : Fin n} (hij : Equivalentes H i j)
    (hjk : Equivalentes H j k) : Equivalentes H i k :=
  ⟨C_sub_C (singleton_subset_iff.2 hij.1) hjk.1, C_sub_C (singleton_subset_iff.2 hjk.2) hij.2⟩

/-- Validade do fecho positivo: em toda valoração em que as regras valem e `S` é verdadeiro,
todo eixo de `C_H(S)` é verdadeiro. -/
theorem C_valido {H : Set (Regra n)} {S : Finset (Fin n)} {v : Fin n → Prop}
    (hH : ∀ h ∈ H, h.Valida v) (hS : ∀ i ∈ S, v i) : ∀ i ∈ C H S, v i := by
  intro i hi
  have hv : Modelo H (S.image pos) v := ⟨fun l hl => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hl
    exact (verd_pos v j).2 (hS j hj), hH⟩
  exact (verd_pos v i).1 (iter_valido hv _ _ (mem_C.1 hi))

/-- O próprio fecho é modelo: a valoração `v j := j ∈ C_H(S)` torna `S` e `H` verdadeiros. -/
theorem C_modelo (H : Set (Regra n)) (S : Finset (Fin n)) :
    (∀ h ∈ H, h.Valida (fun j => j ∈ C H S)) ∧ ∀ i ∈ S, i ∈ C H S := by
  refine ⟨fun h hh hyp => ?_, fun i hi => sub_C H S hi⟩
  apply mem_C.2
  rw [← pontoFixo_estavel]
  exact mem_passo.2 (Or.inr (Or.inl (mem_F.2 ⟨h, hh, rfl, fun j hj => mem_C.1 (hyp j hj)⟩)))

/-- Completude positiva de Horn: `i ∈ C_H(S)` se e só se `Pᵢ` vale em toda valoração em que
`H` e `S` valem (`H ∪ S ⊨ Pᵢ`). -/
theorem C_completo (H : Set (Regra n)) (S : Finset (Fin n)) (i : Fin n) :
    i ∈ C H S ↔ ∀ v : Fin n → Prop, (∀ h ∈ H, h.Valida v) → (∀ j ∈ S, v j) → v i :=
  ⟨fun hi _ hH hS => C_valido hH hS i hi,
   fun h => h (fun j => j ∈ C H S) (C_modelo H S).1 (C_modelo H S).2⟩

/-- Se `i ∉ C_H(S)`, a valoração do fecho é um contramodelo de `H ∪ S ⊨ Pᵢ`. Isso só diz que
as regras de `H` não bastam; não é refutação do enunciado `Pᵢ`. -/
theorem contramodelo (H : Set (Regra n)) (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ C H S) :
    ∃ v : Fin n → Prop, (∀ h ∈ H, h.Valida v) ∧ (∀ j ∈ S, v j) ∧ ¬ v i :=
  ⟨fun j => j ∈ C H S, (C_modelo H S).1, (C_modelo H S).2, hi⟩

theorem iter_vazio (Γ₀ : Finset (Lit n)) : ∀ m, iter (∅ : Set (Regra n)) Γ₀ m = Γ₀
  | 0 => rfl
  | m + 1 => by
    rw [iter_succ, iter_vazio Γ₀ m]
    ext l
    simp [mem_passo, mem_F, mem_R]

theorem C_vazio (S : Finset (Fin n)) : C (∅ : Set (Regra n)) S = S := by
  ext i
  rw [mem_C, pontoFixo, iter_vazio]
  simp

/-- Sem elos certificados, todo eixo é essencial. -/
theorem essenciais_vazio : essenciais (∅ : Set (Regra n)) = univ := by
  ext i
  simp [essenciais, C_vazio]

/-- Sem elos certificados, `μ = n` (8 para os oito eixos). -/
theorem mu_vazio : mu (∅ : Set (Regra n)) = n := by
  have h := (card_essenciais_le_mu (∅ : Set (Regra n)))
  rw [essenciais_vazio, card_univ, Fintype.card_fin] at h
  omega

theorem mu_vazio_oito : mu (∅ : Set (Regra 8)) = 8 := mu_vazio

end ATK.FechamentoDual
