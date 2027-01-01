import ATK.TransporteClay20261231
import Mathlib.NumberTheory.LSeries.HardyZ

-- Serve a: rh. Porte da lógica de Turing do clay-riemann-proof (repositório do usuário) para o kernel.
-- Cada janela passa a depender de dois fatos numéricos (trocas de sinal de Z e contagem), não de "NaReta" inteira.

/-! # Método de Turing no kernel: janela ⇐ sinais de `Z` + contagem

Portado de `ClayRiemannProof/Turing.lean` (commit 63e962fe), com as definições do kernel (`ATK.ZetaSimetria.Z`,
`ATK.RHJanelas.Janela`, `NaReta`). `hardyZ` é a da Mathlib do pino.

* `turing_janela_kernel`: `k + 1` pontos com `k` trocas de sinal de `Z` dentro de `[T₁, T₂]` e no máximo `k` zeros
  na janela dão `NaReta T₁ T₂`.
* `rh_ate_aq_de_turing`: Platt–Trudgian + as 44 janelas, cada uma dada por sinais e contagem, dão
  `RHateSup 3000209302471`.

Os sinais de `Z` e as contagens `N(T₂) − N(T₁)` de uma janela concreta continuam fora do kernel (Arb/FLINT, logs
recuperados em clay-riemann-proof/recuperado): verificar um log no kernel pede avaliação intervalar verificada de
`Z` e a cota de Turing para `N(T)`, que a Mathlib do pino não tem. Sem baixa.
-/

namespace ATK.RHTuring
open Complex ATK.RHJanelas ATK.RHCadeia

noncomputable def pontoReta (t : ℝ) : ℂ := 1 / 2 + t * I

theorem pontoReta_re (t : ℝ) : (pontoReta t).re = 1 / 2 := by simp [pontoReta]
theorem pontoReta_im (t : ℝ) : (pontoReta t).im = t := by simp [pontoReta]
theorem pontoReta_injective : Function.Injective pontoReta := fun a b h => by
  have := congrArg Complex.im h; simpa [pontoReta_im] using this

theorem pontoReta_mem_Z {t : ℝ} (h : hardyZ t = 0) : pontoReta t ∈ ATK.ZetaSimetria.Z :=
  ⟨(hardyZ_eq_zero_iff t).mp h, by rw [pontoReta_re]; norm_num, by rw [pontoReta_re]; norm_num⟩

theorem zero_em_aberto {a b : ℝ} (hab : a ≤ b) (h : hardyZ a * hardyZ b < 0) :
    ∃ t ∈ Set.Ioo a b, hardyZ t = 0 := by
  have ha : hardyZ a ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl 0 h
  have hb : hardyZ b ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl 0 h
  obtain ⟨t, ht, hz⟩ : ∃ t ∈ Set.Icc a b, hardyZ t = 0 := by
    rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc' hab continuous_hardyZ.continuousOn ⟨h2.le, h1.le⟩
    · exact intermediate_value_Icc hab continuous_hardyZ.continuousOn ⟨h1.le, h2.le⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hz⟩
  · rintro rfl; exact ha hz
  · rintro rfl; exact hb hz

theorem trocas_de_sinal {k : ℕ} (t : Fin (k + 1) → ℝ) (ht : StrictMono t)
    (hs : ∀ i : Fin k, hardyZ (t i.castSucc) * hardyZ (t i.succ) < 0) :
    ∃ L : Finset ℝ, L.card = k ∧ ∀ x ∈ L, t 0 < x ∧ x < t (Fin.last k) ∧ hardyZ x = 0 := by
  have hex : ∀ i : Fin k, ∃ x ∈ Set.Ioo (t i.castSucc) (t i.succ), hardyZ x = 0 := fun i =>
    zero_em_aberto (ht.monotone (Fin.castSucc_lt_succ (i := i)).le) (hs i)
  choose z hz hz0 using hex
  have hmono : StrictMono z := by
    intro i j hij
    calc z i < t i.succ := (hz i).2
      _ ≤ t j.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      _ < z j := (hz j).1
  refine ⟨Finset.univ.image z, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨lt_of_le_of_lt (ht.monotone (Fin.zero_le _)) (hz i).1,
      lt_of_lt_of_le (hz i).2 (ht.monotone (Fin.le_last _)), hz0 i⟩

theorem turing_logica {T₁ T₂ : ℝ} {k : ℕ} (hN : (Janela T₁ T₂).encard ≤ k) (L : Finset ℝ)
    (hLk : L.card = k) (hL : ∀ x ∈ L, T₁ < x ∧ x ≤ T₂ ∧ hardyZ x = 0) : NaReta T₁ T₂ := by
  set M : Set ℂ := pontoReta '' (L : Set ℝ) with hM
  have hMsub : M ⊆ Janela T₁ T₂ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h0⟩ := hL x hx
    exact ⟨pontoReta_mem_Z h0, by rw [pontoReta_im]; exact h1, by rw [pontoReta_im]; exact h2⟩
  have hMcard : M.encard = k := by
    rw [hM, pontoReta_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hLk]
  have hMfin : M.Finite := (L.finite_toSet).image _
  have hEq : M = Janela T₁ T₂ := hMfin.eq_of_subset_of_encard_le hMsub (by rw [hMcard]; exact hN)
  intro s hs
  rw [← hEq] at hs
  obtain ⟨x, -, rfl⟩ := hs
  exact pontoReta_re x

/-- **Janela do kernel pelo método de Turing.** -/
theorem turing_janela_kernel {T₁ T₂ : ℝ} {k : ℕ} (t : Fin (k + 1) → ℝ) (ht : StrictMono t)
    (hs : ∀ i : Fin k, hardyZ (t i.castSucc) * hardyZ (t i.succ) < 0)
    (h1 : T₁ ≤ t 0) (h2 : t (Fin.last k) ≤ T₂) (hN : (Janela T₁ T₂).encard ≤ k) :
    NaReta T₁ T₂ := by
  obtain ⟨L, hLk, hL⟩ := trocas_de_sinal t ht hs
  refine turing_logica hN L hLk fun x hx => ?_
  obtain ⟨hx1, hx2, hx0⟩ := hL x hx
  exact ⟨lt_of_le_of_lt h1 hx1, (lt_of_lt_of_le hx2 h2).le, hx0⟩

/-- Certificado de Turing de uma janela: os dois fatos numéricos que o log Arb afirma. -/
def CertTuring (T₁ T₂ : ℝ) : Prop :=
  ∃ k : ℕ, ∃ t : Fin (k + 1) → ℝ, StrictMono t ∧ (∀ i : Fin k, hardyZ (t i.castSucc) * hardyZ (t i.succ) < 0) ∧
    T₁ ≤ t 0 ∧ t (Fin.last k) ≤ T₂ ∧ (Janela T₁ T₂).encard ≤ k

theorem naReta_de_cert {T₁ T₂ : ℝ} (h : CertTuring T₁ T₂) : NaReta T₁ T₂ := by
  obtain ⟨k, t, ht, hs, h1, h2, hN⟩ := h
  exact turing_janela_kernel t ht hs h1 h2 hN

/-- Cada par consecutivo de uma lista tem certificado de Turing. -/
def CadeiaCert : List ℝ → Prop
  | a :: b :: r => CertTuring a b ∧ CadeiaCert (b :: r)
  | _ => True

theorem cadeia_de_cert : ∀ l : List ℝ, CadeiaCert l → Cadeia l
  | [] , _ => trivial
  | [_], _ => trivial
  | a :: b :: r, ⟨h, hr⟩ => ⟨naReta_de_cert h, cadeia_de_cert (b :: r) hr⟩

/-- Platt–Trudgian e as 44 janelas, cada uma por certificado de Turing, dão RH até 3 000 209 302 471. -/
theorem rh_ate_aq_de_turing (hPT : RHateSup 3000175332800) (hc : CadeiaCert fronteiras) :
    RHateSup 3000209302471 :=
  rh_ate_aq.1 ⟨hPT, cadeia_de_cert _ hc⟩

#print axioms turing_janela_kernel
#print axioms rh_ate_aq_de_turing
end ATK.RHTuring
