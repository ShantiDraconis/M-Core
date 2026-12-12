import Mathlib

/-!
# Verificação no kernel sem GitHub Actions

Cole este arquivo em https://live.lean-lang.org (Lean + Mathlib no navegador). O arquivo verifica:

1. **B8, caso quadrado com `4 ∣ n`** — cópia de `MPrivate/Other/DarmonMerelSquareFour.lean`.
2. **Lemas A3** — cópia de `MPrivate/NS/ThirdCoefficient/DecomposedA3Certificates.lean`.
3. **`FINAL_ROOT` V2 genérico** — um testemunho `⟨I, v⟩` existe exatamente quando os metadados e
   todos os enunciados da especificação valem. É a lógica de `ATK/FinalRootSpec.lean`; a
   instância com os campos reais de `Produtores M` e `Lacunas H Y` precisa do build do ATK.

Resultado esperado: nenhum erro, e cada `#print axioms` mostrando no máximo
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Verificacao

/-! ## 1. B8, caso quadrado, expoente múltiplo de 4 -/

/-- Nenhum `a, b > 0` e expoente `n` com `4 ∣ n` satisfazem `aⁿ + bⁿ = c²`. -/
theorem darmonMerel_sq_of_four_dvd {a b c n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 4 ∣ n) :
    a ^ n + b ^ n ≠ c ^ 2 := by
  obtain ⟨k, rfl⟩ := hn
  intro h
  have hA : ((a : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
  have hB : ((b : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
  refine not_fermat_42 hA hB (c := (c : ℤ)) ?_
  have h' : (a : ℤ) ^ (4 * k) + (b : ℤ) ^ (4 * k) = (c : ℤ) ^ 2 := by exact_mod_cast h
  calc ((a : ℤ) ^ k) ^ 4 + ((b : ℤ) ^ k) ^ 4
      = (a : ℤ) ^ (4 * k) + (b : ℤ) ^ (4 * k) := by rw [← pow_mul, ← pow_mul, mul_comm k 4]
    _ = (c : ℤ) ^ 2 := h'

/-! ## 2. Lemas A3 -/

section A3

variable {State : Type*}

/-- Soma dos três mecanismos candidatos. -/
def a3Sum (aLow aCross aAlign : State → ℝ → ℝ) (u : State) (t : ℝ) : ℝ :=
  aLow u t + aCross u t + aAlign u t

/-- Não negatividade componente a componente dá T1 para a soma. -/
theorem a3Sum_nonnegative (aLow aCross aAlign : State → ℝ → ℝ)
    (hLow : ∀ u t, 0 ≤ aLow u t) (hCross : ∀ u t, 0 ≤ aCross u t)
    (hAlign : ∀ u t, 0 ≤ aAlign u t) :
    ∀ u t, 0 ≤ a3Sum aLow aCross aAlign u t := by
  intro u t
  unfold a3Sum
  exact add_nonneg (add_nonneg (hLow u t) (hCross u t)) (hAlign u t)

/-- Lei de escala crítica de uma componente. -/
def ComponentCriticalScaling (scale : ℝ → State → State) (a : State → ℝ → ℝ) : Prop :=
  ∀ u t lambda, 0 < lambda → a (scale lambda u) t = lambda ^ 2 * a u (lambda ^ 2 * t)

/-- Escala de grau 2 componente a componente dá T2 para a soma. -/
theorem a3Sum_critical_scaling (scale : ℝ → State → State) (aLow aCross aAlign : State → ℝ → ℝ)
    (hLow : ComponentCriticalScaling scale aLow) (hCross : ComponentCriticalScaling scale aCross)
    (hAlign : ComponentCriticalScaling scale aAlign) :
    ComponentCriticalScaling scale (a3Sum aLow aCross aAlign) := by
  intro u t lambda hlambda
  unfold a3Sum
  rw [hLow u t lambda hlambda, hCross u t lambda hlambda, hAlign u t lambda hlambda]
  ring

end A3

/-! ## 3. `FINAL_ROOT` V2: o que um testemunho exige -/

/-- Campos de `MCore.GlobalVerification.VerificationSpec`. -/
structure VerificationSpec where
  Obligation : Type
  statement : Obligation → Prop
  complete : Prop
  faithful : Prop
  provenance : Prop
  empiricalValidation : Prop

/-- Campos de `MCore.GlobalVerification.UniversalIndex`. -/
structure UniversalIndex (S : VerificationSpec) where
  covered : S.Obligation → Prop
  dependency : S.Obligation → S.Obligation → Prop

/-- `VERIFIED_INDEX` da V2. -/
abbrev VERIFIED_INDEX {S : VerificationSpec} (I : UniversalIndex S) : Prop :=
  S.complete ∧ S.faithful ∧ S.provenance ∧ S.empiricalValidation ∧
  (∀ p, I.covered p) ∧ WellFounded I.dependency ∧ (∀ p, S.statement p)

/-- `V2.FINAL_ROOT`: o tipo dos testemunhos `⟨I, v⟩`. -/
abbrev FINAL_ROOT (S : VerificationSpec) : Type :=
  { I : UniversalIndex S // VERIFIED_INDEX I }

/-- **Exatidão**: existe `⟨I, v⟩` se e somente se os metadados e todos os enunciados valem. -/
theorem final_root_nonempty_iff (S : VerificationSpec) :
    Nonempty (FINAL_ROOT S) ↔
      S.complete ∧ S.faithful ∧ S.provenance ∧ S.empiricalValidation ∧ ∀ p, S.statement p := by
  constructor
  · rintro ⟨r⟩
    exact ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2.2⟩
  · rintro ⟨hc, hf, hpr, he, hs⟩
    refine ⟨⟨⟨fun _ => True, fun _ _ => False⟩, hc, hf, hpr, he, fun _ => trivial, ?_, hs⟩⟩
    exact WellFounded.intro fun a => Acc.intro a fun _ h => False.elim h

/-- Com oito enunciados `P 0, …, P 7` (no ATK: os oito produtores), o testemunho existe se e
somente se os metadados valem e os oito enunciados valem. -/
theorem final_root_oito (P : Fin 8 → Prop) (c f pr e : Prop) :
    Nonempty (FINAL_ROOT ⟨Fin 8, P, c, f, pr, e⟩) ↔ c ∧ f ∧ pr ∧ e ∧ ∀ i, P i :=
  final_root_nonempty_iff _

end Verificacao

#print axioms Verificacao.darmonMerel_sq_of_four_dvd
#print axioms Verificacao.a3Sum_nonnegative
#print axioms Verificacao.a3Sum_critical_scaling
#print axioms Verificacao.final_root_nonempty_iff
#print axioms Verificacao.final_root_oito
