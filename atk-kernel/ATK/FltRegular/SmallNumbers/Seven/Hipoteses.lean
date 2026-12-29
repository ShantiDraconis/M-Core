module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Tactic.NormNum.Prime

public import ATK.FltRegular.SmallNumbers.Cyclotomic
import ATK.FltRegular.SmallNumbers.OrderOf
public import ATK.FltRegular.SmallNumbers.Seven.Seven

/-!
# Hipóteses explícitas de `pid2` e `pid5` para usos ciclotômicos

`IsCyclotomicExtension.Rat.pid2` e `pid5` recebem uma hipótese `h` sobre os primos até a cota
de Minkowski de `K`. Para `n` genérico essa hipótese não vale (por exemplo, `ℚ(ζ₂₃)` não é
principal), então ela não pode ser provada como enunciado universal. O caso `n = 7`
usa `Rat.seven_pid` via `pid6`. Outros usos concretos no M-Core incluem
`n = 11, 13, 17, 19` nos módulos `FermatOnze`, `FermatTreze`,
`FermatDezessete` e `FermatDezenove`.

Aqui cada passo interno da cadeia vira um lema (`hip5_de_hip6`, `hip4_de_hip5`, `hip3_de_hip4`,
`hip2_de_hip3`) e, para `n = 7`, as hipóteses exatas de `pid2` e `pid5` saem como termos
fechados (`hip2_sete`, `hip5_sete`). Os consumidores originais são reproduzidos em
`pid2_sete` e `pid5_sete`.
-/

@[expose] public section

open NumberField Module NumberField.InfinitePlace Nat Real RingOfIntegers Finset Multiset
  IsCyclotomicExtension.Rat Polynomial cyclotomic UniqueFactorizationMonoid Ideal

set_option linter.unusedSectionVars false

namespace ATK.HipotesesPID

section geral

variable (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {n} ℚ K] [hn : Fact (Nat.Prime n)]

local notation "M " K:70 => (4 / π) ^ nrComplexPlaces K *
  ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|)

local notation3 "θ" => (IsCyclotomicExtension.zeta_spec n ℚ K).toInteger

/-- Hipótese de `pid2`. -/
def Hip2 : Prop := ∀ p ∈ Finset.Icc 1 ⌊(M K)⌋₊, (hp : p.Prime) → p ≠ n →
    haveI : Fact (p.Prime) := ⟨hp⟩
      ∃ P : ℤ[X], P.Monic ∧ P.map (Int.castRingHom (ZMod p)) ∈ monicFactorsMod θ p ∧
        (⌊(M K)⌋₊ < p ^ P.natDegree ∨
          Submodule.IsPrincipal (span {↑p, aeval θ P}))

/-- Hipótese de `pid3`. -/
def Hip3 : Prop := ∀ p ∈ Finset.Icc 1 ⌊(M K)⌋₊, (hp : p.Prime) → (hpn : p ≠ n) →
    haveI : Fact (p.Prime) := ⟨hp⟩
      ∃ P Q A : ℤ[X],
        P.Monic ∧ orderOf (ZMod.unitOfCoprime _ (uff hn.1 hpn)) = P.natDegree ∧
          P * Q + p * A = cyclotomic n ℤ ∧
        (⌊(M K)⌋₊ < p ^ P.natDegree ∨
          Submodule.IsPrincipal (span {↑p, aeval θ P}))

/-- Hipótese de `pid4`. -/
def Hip4 : Prop := ∀ p ∈ Finset.Icc 1 ⌊(M K)⌋₊, (hp : p.Prime) → (hpn : p ≠ n) →
    haveI : Fact (p.Prime) := ⟨hp⟩
      ∃ P Q A G Qp Rp QP RP C1 C2 : ℤ[X],
        P.Monic ∧ orderOf (ZMod.unitOfCoprime _ (uff hn.1 hpn)) = P.natDegree
          ∧ P * Q + p * A = cyclotomic n ℤ ∧
            (⌊(M K)⌋₊ < p ^ P.natDegree ∨
              (p = G * Qp + Rp * (cyclotomic n ℤ) ∧ P = G * QP + RP * (cyclotomic n ℤ) ∧
               G = C1 * P + C2 * p ))

/-- Hipótese de `pid5`. -/
def Hip5 : Prop := ∀ p ∈ Finset.Icc 1 ⌊(M K)⌋₊, (hp : p.Prime) → (hpn : p ≠ n) →
    haveI : Fact (p.Prime) := ⟨hp⟩
    ⌊(M K)⌋₊ < p ^ orderOf (ZMod.unitOfCoprime _ (uff hn.1 hpn)) ∨
    ∃ P Q A G Qp Rp QP RP C1 C2 : ℤ[X],
      P.Monic ∧ orderOf (ZMod.unitOfCoprime _ (uff hn.1 hpn)) = P.natDegree
        ∧ P * Q + p * A = cyclotomic n ℤ ∧ (p = G * Qp + Rp * (cyclotomic n ℤ) ∧
          P = G * QP + RP * (cyclotomic n ℤ) ∧ G = C1 * P + C2 * p)

/-- Hipótese de `pid6`. -/
def Hip6 : Prop := ∀ p ∈ Finset.Icc 1 ⌊(M K)⌋₊, (hp : p.Prime) → (hpn : p ≠ n) →
    haveI : Fact (p.Prime) := ⟨hp⟩
    Nat.log p ⌊(M K)⌋₊ < orderOf (ZMod.unitOfCoprime _ (uff hn.1 hpn)) ∨
    ∃ P Q A G Qp Rp QP RP C1 C2 : ℤ[X],
      P.Monic ∧ orderOf (ZMod.unitOfCoprime _ (uff hn.1 hpn)) = P.natDegree
        ∧ P * Q + p * A = cyclotomic n ℤ ∧ (p = G * Qp + Rp * (cyclotomic n ℤ) ∧
          P = G * QP + RP * (cyclotomic n ℤ) ∧ G = C1 * P + C2 * p)

open nonZeroDivisors in
theorem hip5_de_hip6 (h : Hip6 n K) : Hip5 n K := by
  unfold Hip6 at h; unfold Hip5
  intro p hple hp hpn
  rcases h p hple hp hpn with H | H
  · left
    refine (Nat.log_lt_iff_lt_pow hp.one_lt ?_).mp H
    simp only [ne_eq, floor_eq_zero, not_lt]
    obtain ⟨I, -, hI⟩ := exists_ideal_in_class_of_norm_le (1 : ClassGroup (𝓞 K))
    exact le_trans (one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr I.2))) hI
  · right
    exact H

theorem hip4_de_hip5 (h : Hip5 n K) : Hip4 n K := by
  unfold Hip5 at h; unfold Hip4
  intro p hple hp hpn
  have : Fact (p.Prime) := ⟨hp⟩
  rcases h p hple hp hpn with H | H
  · obtain ⟨P', hP'⟩ := exists_mem_normalizedFactors (cyclotomic_ne_zero n (ZMod p))
      (not_isUnit_of_degree_pos _ <| degree_cyclotomic_pos _ _ (NeZero.pos n))
    obtain ⟨hP'irr, hP'mo, Q', hQ'⟩ :=
      (Polynomial.mem_normalizedFactors_iff (cyclotomic_ne_zero n (ZMod p))).mp hP'
    obtain ⟨P, hP, hPdeg, hPmo⟩ := lifts_and_degree_eq_and_monic ((mem_lifts P').mpr
      (map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) _)) hP'mo
    obtain ⟨Q, hQ⟩ := ((mem_lifts Q').mp (map_surjective _
      (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) _))
    set A' := cyclotomic n ℤ - P * Q with hA'def
    obtain ⟨A, hA⟩ : ↑p ∣ A' := by
      rw [← C_eq_natCast, C_dvd_iff_dvd_coeff]
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hA'def, coeff_sub, Int.cast_sub,
        ← eq_intCast (Int.castRingHom _), ← eq_intCast (Int.castRingHom _), ← coeff_map,
        ← coeff_map, ← coeff_sub, Polynomial.map_mul, map_cyclotomic, hP, hQ, hQ']
      simp
    have H : orderOf (ZMod.unitOfCoprime p (uff hn.1 hpn)) = P.natDegree := by
      rw [natDegree_eq_of_degree_eq hPdeg]
      convert (natDegree_of_dvd_cyclotomic_of_irreducible (f := 1) (p := p) (by simp)
        (by simpa using uff hn.1 hpn) ⟨Q', hQ'⟩ hP'irr).symm
      simp
    refine ⟨P, Q, A, 0, 0, 0, 0, 0, 0, 0, hPmo, H, by simp [← hA, A'], ?_⟩
    · left
      rwa [← H]
  · obtain ⟨P, Q, A, G, Qp, Rp, QP, RP, C1, C2, hPmo, hP, hQA, hG, H1, H2⟩ := H
    exact ⟨P, Q, A, G, Qp, Rp, QP, RP, C1, C2, hPmo, hP, hQA, Or.inr ⟨hG, H1, H2⟩⟩

theorem hip3_de_hip4 (h : Hip4 n K) : Hip3 n K := by
  unfold Hip4 at h; unfold Hip3
  intro p hple hp hpn
  obtain ⟨P, Q, A, G, Qp, Rp, QP, RP, C1, C2, hPmo, hP, hQA, hM⟩ := h p hple hp hpn
  refine ⟨P, Q, A, hPmo, hP, hQA, ?_⟩
  rcases hM with H | ⟨Hp, HP, HG⟩
  · exact Or.inl H
  · right
    refine ⟨aeval θ G, le_antisymm (span_le.mpr <| fun x hx ↦ ?_) (span_le.mpr ?_)⟩
    · rcases hx with rfl | rfl
      · simp only [submodule_span_eq, SetLike.mem_coe, mem_span_singleton]
        refine ⟨aeval θ Qp, ?_⟩
        rw [← aeval_mul, ← sub_eq_iff_eq_add.mpr Hp]
        simp [← minpoly n K]
      · simp only [submodule_span_eq, SetLike.mem_coe, mem_span_singleton]
        refine ⟨aeval θ QP, ?_⟩
        rw [← aeval_mul, ← sub_eq_iff_eq_add.mpr HP]
        simp [← minpoly n K]
    · simp only [Set.singleton_subset_iff, SetLike.mem_coe, HG, _root_.map_add, map_mul,
        map_natCast]
      exact add_mem (mul_mem_left _ _ (subset_span (by simp)))
        (mul_mem_left _ _ (subset_span (by simp)))

theorem hip2_de_hip3 (h : Hip3 n K) : Hip2 n K := by
  unfold Hip3 at h; unfold Hip2
  intro p hple hp hpn
  have : Fact (p.Prime) := ⟨hp⟩
  obtain ⟨P, Q, A, hPmo, hP, hQA, hM⟩ := h p hple hp hpn
  have : P.map (Int.castRingHom (ZMod p)) ∣ cyclotomic n (ZMod p) := by
    refine ⟨Q.map (Int.castRingHom (ZMod p)), ?_⟩
    simp [← map_cyclotomic n (Int.castRingHom (ZMod p)), ← hQA]
  refine ⟨P, hPmo, mem_toFinset.mpr <| (Polynomial.mem_normalizedFactors_iff
    (((minpoly.monic (isIntegral θ)).map _).ne_zero)).mpr ⟨?_, hPmo.map _,
    by simp [IsCyclotomicExtension.Rat.minpoly, ← hQA]⟩, hM⟩
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (fun h ↦ ?_) this
    (by simp [← hP, hPmo])
  exact hp.ne_one <| ((Nat.dvd_prime hn.1).1 h).resolve_right hpn

end geral

section sete

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]

/-- A hipótese de `pid6` para `n = 7`: o corpo do argumento de `Rat.seven_pid`. -/
theorem hip6_sete : Hip6 7 K := by
  unfold Hip6
  rw [M7, cyclotomic_7]
  intro p hple hp hpn
  fin_cases hple
  any_goals norm_num at hp
  all_goals
    left
    simp only [reduceAdd]
    refine orderOf_lt_of (by norm_num) (fun i hi hipos ↦ ?_)
    have hmem := Finset.mem_Icc.mpr ⟨hipos, hi⟩
    fin_cases hmem <;> norm_num

/-- Hipótese exata de `pid5` para `n = 7` (linha 1887 do registro). -/
theorem hip5_sete : Hip5 7 K := hip5_de_hip6 7 K (hip6_sete K)

/-- Hipótese exata de `pid2` para `n = 7` (linha 1884 do registro). -/
theorem hip2_sete : Hip2 7 K :=
  hip2_de_hip3 7 K (hip3_de_hip4 7 K (hip4_de_hip5 7 K (hip5_sete K)))

/-- Consumidor original `pid5`, reproduzido em `n = 7`. -/
theorem pid5_sete : IsPrincipalIdealRing (𝓞 K) := pid5 7 (hip5_sete K)

/-- Consumidor original `pid2`, reproduzido em `n = 7`. -/
theorem pid2_sete : IsPrincipalIdealRing (𝓞 K) := pid2 7 (hip2_sete K)

end sete

end ATK.HipotesesPID
