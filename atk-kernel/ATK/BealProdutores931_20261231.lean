import ATK.BealReduction
import ATK.BealResidualPrimeRepair
import ATK.BealT59ConductorRepair
import ATK.BealDarmonMerel
import ATK.BridgeReduction
import ATK.FermatRegular

-- Serve a: beal (#931, os 5 produtores condicionais genuínos). Sem baixa.

/-! # Beal — os 5 produtores condicionais do #931 no kernel

Os 5 produtores (atk-beal-public, commit 4a47744a) que M-private #295 classificou como condicionais
genuínos, com a hipótese aberta de cada um escrita no kernel e o que dá para provar ou refutar.

## ABC (P931-030 `Beal_of_ABC_and_finite_check`, P931-031 `BealABCConditionalProof.toBeal`)
* `beal_iff_tail_and_check`: para TODO `N`, Beal ⇔ (cauda `c > N`) ∧ (verificação `c ≤ N`).
* `abc_decorativo`: o parâmetro `ABCStatement` não faz trabalho: com `A := True` o pacote do produtor
  existe se e só se Beal vale. O conteúdo está todo na "redução" e na "verificação".
* `check_below_infinito`: refutação do enquadramento "verificação finita": para `c ≤ 2` já há infinitas
  soluções (`2ⁿ + 2ⁿ = 2ⁿ⁺¹`), então `CheckBelow N` não é uma busca finita para `N ≥ 2`.

## T59 (P931-105 `T59_modular_materializer_closes_beal`, P931-108 `T59_beyondThree_and_residual_close_beal`)
* `t59_beyondThree_iff_flt`: a hipótese `T59FLTBeyondThree` (FLT para primos `> 3`) é exatamente FLT (B2).
* `t59_beyondThree_ate19`: no kernel ela vale para todo primo `3 < p ≤ 19`.
* `beal_imp_t59_residual`: Beal ⇒ eliminação do resíduo T59 (o resíduo não é mais forte que Beal).

## Q1–Q7 (P931-003 `ATK_all_answers_close_beal`)
* `beal_iff_sete`: Beal ⇔ Q1 ∧ … ∧ Q7 no kernel (as 7 famílias de assinaturas reduzidas `4`/primo ímpar).
* `q1_fechada`: Q1 (`4,4,4`) incondicional (FLT(4)).
* `q2_de_flt`, `q2_ate19`: Q2 (`p,p,p`) segue de FLT; vale no kernel para `p ≤ 19`.
* `q3_443_de_dm`, `q4_pp4_de_dm`: subfamílias de Q3 e Q4 sob a ponte publicada B8 (Darmon–Merel).
* Q5, Q6, Q7 sem nenhum caso fechado aqui.
-/

namespace ATK.BealProdutores931
open ATK.Conditional.Beal ATK.BealReduction ATK.BealResidualPrimeRepair ATK.BealT59ConductorRepair
open ATK.BealDarmonMerel

/-! ## Comum -/

/-- `x, y, z` sem solução com bases positivas dois a dois coprimas. -/
def Sem (x y z : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c → a ^ x + b ^ y ≠ c ^ z

theorem beal_iff_noCoprime : BealConjecture ↔ noCoprimeSolutions := by
  rw [beal_iff_primitive]
  constructor
  · intro h a b c x y z ha hb hc hx hy hz hab _ _
    exact h a b c x y z ha hb hc hx hy hz hab
  · intro h a b c x y z ha hb hc hx hy hz hab heq
    exact h a b c x y z ha hb hc hx hy hz hab
      (coprime_ac_de_ab (by omega) (by omega) heq hab)
      (coprime_bc_de_ab (by omega) (by omega) heq hab) heq

theorem beal_iff_reduzido : BealConjecture ↔ ∀ x y z, allowed x → allowed y → allowed z → Sem x y z := by
  rw [beal_iff_noCoprime, noCoprimeSolutions_iff_reduced]
  exact ⟨fun h x y z hx hy hz a b c ha hb hc hab hac hbc => h a b c x y z ha hb hc hx hy hz hab hac hbc,
    fun h a b c x y z ha hb hc hx hy hz hab hac hbc => h x y z hx hy hz a b c ha hb hc hab hac hbc⟩

/-! ## ABC -/

def TailAbove (N : ℕ) : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z → N < c →
    a ^ x + b ^ y = c ^ z → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

def CheckBelow (N : ℕ) : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z → c ≤ N →
    a ^ x + b ^ y = c ^ z → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

/-- Forma do produtor ABC, com `ABCStatement` livre. -/
theorem beal_of_abc_parts {A : Prop} {N : ℕ} (hA : A) (R : A → TailAbove N) (C : CheckBelow N) :
    BealConjecture := by
  intro a b c x y z ha hb hc hx hy hz heq
  rcases le_or_gt c N with h | h
  · exact C a b c x y z ha hb hc hx hy hz h heq
  · exact R hA a b c x y z ha hb hc hx hy hz h heq

theorem beal_iff_tail_and_check (N : ℕ) : BealConjecture ↔ TailAbove N ∧ CheckBelow N :=
  ⟨fun h => ⟨fun a b c x y z ha hb hc hx hy hz _ heq => h a b c x y z ha hb hc hx hy hz heq,
    fun a b c x y z ha hb hc hx hy hz _ heq => h a b c x y z ha hb hc hx hy hz heq⟩,
   fun ⟨R, C⟩ => beal_of_abc_parts (A := True) trivial (fun _ => R) C⟩

/-- O parâmetro ABC é decorativo: o pacote do produtor existe (com `A := True`) sse Beal. -/
theorem abc_decorativo (N : ℕ) :
    (∃ A : Prop, A ∧ (A → TailAbove N) ∧ CheckBelow N) ↔ BealConjecture :=
  ⟨fun ⟨_, hA, R, C⟩ => beal_of_abc_parts hA R C,
   fun h => ⟨True, trivial, fun _ => ((beal_iff_tail_and_check N).1 h).1,
     ((beal_iff_tail_and_check N).1 h).2⟩⟩

/-- Soluções com `c ≤ 2`, como sêxtuplas. -/
def SolAte (N : ℕ) : Set (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {s | 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2.1 ∧ 2 < s.2.2.2.1 ∧ 2 < s.2.2.2.2.1 ∧ 2 < s.2.2.2.2.2 ∧
    s.2.2.1 ≤ N ∧ s.1 ^ s.2.2.2.1 + s.2.1 ^ s.2.2.2.2.1 = s.2.2.1 ^ s.2.2.2.2.2}

/-- REFUTAÇÃO do enquadramento "verificação finita": para `N ≥ 2` há infinitas soluções com `c ≤ N`. -/
theorem check_below_infinito {N : ℕ} (hN : 2 ≤ N) : (SolAte N).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (2, 2, 2, n + 3, n + 3, n + 4)) ?_ ?_
  · intro m n h; simp only [Prod.mk.injEq] at h; omega
  · intro n
    simp only [SolAte, Set.mem_setOf_eq]
    refine ⟨by norm_num, by norm_num, by norm_num, by omega, by omega, by omega, hN, ?_⟩
    rw [show n + 4 = (n + 3) + 1 by omega, pow_succ]; ring

/-! ## T59 -/

/-- Hipótese do produtor T59, na forma do kernel. -/
def T59FLTBeyondThree : Prop := ∀ p : ℕ, p.Prime → 3 < p → FermatLastTheoremFor p

theorem t59_beyondThree_iff_flt : T59FLTBeyondThree ↔ FermatLastTheorem := by
  rw [ATK.BridgeReduction.flt_iff_primos_ge_cinco]
  constructor
  · intro h p hp h5; exact h p hp (by omega)
  · intro h p hp h3
    have : p ≠ 4 := by rintro rfl; norm_num at hp
    exact h p hp (by omega)

theorem t59_beyondThree_ate19 : ∀ p : ℕ, p.Prime → 3 < p → p ≤ 19 → FermatLastTheoremFor p := by
  intro p hp h3 h19
  interval_cases p <;> norm_num at hp
  · exact ATK.FermatRegular.flt_cinco
  · exact ATK.FermatRegular.flt_sete
  · exact ATK.FermatRegular.flt_onze
  · exact ATK.FermatRegular.flt_treze
  · exact ATK.FermatRegular.flt_dezessete
  · exact ATK.FermatRegular.flt_dezenove

/-- Beal elimina todo candidato residual T59. -/
theorem beal_imp_t59_residual (h : BealConjecture) : ∀ d : T59ResidualCandidate, False := by
  intro d
  obtain ⟨p, hp, hpa, hpb, -⟩ := h d.a d.b d.c d.x d.y d.z d.a_pos d.b_pos d.c_pos
    (d.x_reduced.1) (d.y_reduced.1) (d.z_reduced.1) d.equation
  exact d.pairwisePrimitive.1 ⟨p, hp.one_lt, hpa, hpb⟩

/-! ## Q1–Q7 -/

def F1 (x y z : ℕ) : Prop := x = 4 ∧ y = 4 ∧ z = 4
def F2 (x y z : ℕ) : Prop := x ≠ 4 ∧ x = y ∧ y = z
def F3 (x y z : ℕ) : Prop := (x = 4 ∧ y = 4 ∧ z ≠ 4) ∨ (x = 4 ∧ y ≠ 4 ∧ z = 4) ∨ (x ≠ 4 ∧ y = 4 ∧ z = 4)
def F4 (x y z : ℕ) : Prop :=
  (x = 4 ∧ y ≠ 4 ∧ z ≠ 4 ∧ y = z) ∨ (x ≠ 4 ∧ y = 4 ∧ z ≠ 4 ∧ x = z) ∨ (x ≠ 4 ∧ y ≠ 4 ∧ z = 4 ∧ x = y)
def F5 (x y z : ℕ) : Prop :=
  (x = 4 ∧ y ≠ 4 ∧ z ≠ 4 ∧ y ≠ z) ∨ (x ≠ 4 ∧ y = 4 ∧ z ≠ 4 ∧ x ≠ z) ∨ (x ≠ 4 ∧ y ≠ 4 ∧ z = 4 ∧ x ≠ y)
def F6 (x y z : ℕ) : Prop :=
  x ≠ 4 ∧ y ≠ 4 ∧ z ≠ 4 ∧ ((x = y ∧ y ≠ z) ∨ (x = z ∧ x ≠ y) ∨ (y = z ∧ x ≠ y))
def F7 (x y z : ℕ) : Prop := x ≠ 4 ∧ y ≠ 4 ∧ z ≠ 4 ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z

theorem cobertura (x y z : ℕ) : F1 x y z ∨ F2 x y z ∨ F3 x y z ∨ F4 x y z ∨ F5 x y z ∨ F6 x y z ∨ F7 x y z := by
  unfold F1 F2 F3 F4 F5 F6 F7
  by_cases hx : x = 4 <;> by_cases hy : y = 4 <;> by_cases hz : z = 4 <;>
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all

/-- A família `i` está fechada: nenhuma solução reduzida coprima nela. -/
def Q (F : ℕ → ℕ → ℕ → Prop) : Prop := ∀ x y z, allowed x → allowed y → allowed z → F x y z → Sem x y z

/-- **Beal ⇔ Q1 ∧ … ∧ Q7** (equivalência; não fecha nada sozinha). -/
theorem beal_iff_sete : BealConjecture ↔
    Q F1 ∧ Q F2 ∧ Q F3 ∧ Q F4 ∧ Q F5 ∧ Q F6 ∧ Q F7 := by
  rw [beal_iff_reduzido]
  constructor
  · intro h
    exact ⟨fun x y z hx hy hz _ => h x y z hx hy hz, fun x y z hx hy hz _ => h x y z hx hy hz,
      fun x y z hx hy hz _ => h x y z hx hy hz, fun x y z hx hy hz _ => h x y z hx hy hz,
      fun x y z hx hy hz _ => h x y z hx hy hz, fun x y z hx hy hz _ => h x y z hx hy hz,
      fun x y z hx hy hz _ => h x y z hx hy hz⟩
  · rintro ⟨q1, q2, q3, q4, q5, q6, q7⟩ x y z hx hy hz
    rcases cobertura x y z with h | h | h | h | h | h | h
    · exact q1 x y z hx hy hz h
    · exact q2 x y z hx hy hz h
    · exact q3 x y z hx hy hz h
    · exact q4 x y z hx hy hz h
    · exact q5 x y z hx hy hz h
    · exact q6 x y z hx hy hz h
    · exact q7 x y z hx hy hz h

theorem sem_de_flt {n : ℕ} (hF : FermatLastTheoremFor n) : Sem n n n :=
  fun a b c ha hb hc _ _ _ => hF a b c ha.ne' hb.ne' hc.ne'

/-- **Q1 fechada** (FLT(4) da Mathlib). -/
theorem q1_fechada : Q F1 := by
  rintro x y z - - - ⟨rfl, rfl, rfl⟩
  exact sem_de_flt fermatLastTheoremFour

/-- Q2 segue de FLT (B2). -/
theorem q2_de_flt (hF : FermatLastTheorem) : Q F2 := by
  rintro x y z hx - - ⟨h4, rfl, rfl⟩
  exact sem_de_flt (hF x (allowed_gt_two hx))

/-- Q2 no kernel para `p ≤ 19`. -/
theorem q2_ate19 : ∀ x y z, allowed x → allowed y → allowed z → F2 x y z → x ≤ 19 → Sem x y z := by
  rintro x y z hx - - ⟨h4, rfl, rfl⟩ h19
  rcases hx with rfl | ⟨hp, h2⟩
  · exact absurd rfl h4
  · by_cases h3 : x = 3
    · subst h3; exact sem_de_flt fermatLastTheoremThree
    · exact sem_de_flt (t59_beyondThree_ate19 x hp (by omega) h19)

/-- Subfamília `(4,4,3)` de Q3 sob B8 (`DarmonMerelCube`). -/
theorem q3_443_de_dm (hDM : DarmonMerelCube) : Sem 4 4 3 := fun a b c ha hb _ hab _ _ =>
  sem_solucao_dm_cube hDM (n := 4) (by norm_num) dvd_rfl dvd_rfl dvd_rfl ha hb hab

/-- Subfamília `(p,p,4)`, `p ≥ 5`, de Q4 sob B8 (`DarmonMerelSq`). -/
theorem q4_pp4_de_dm (hDM : DarmonMerelSq) {p : ℕ} (hp : 5 ≤ p) : Sem p p 4 :=
  fun a b c ha hb _ hab _ _ =>
    sem_solucao_dm_sq hDM (n := p) (by omega) dvd_rfl dvd_rfl ⟨2, rfl⟩ ha hb hab

#print axioms beal_iff_noCoprime
#print axioms beal_iff_reduzido
#print axioms beal_iff_tail_and_check
#print axioms abc_decorativo
#print axioms check_below_infinito
#print axioms t59_beyondThree_iff_flt
#print axioms t59_beyondThree_ate19
#print axioms beal_imp_t59_residual
#print axioms cobertura
#print axioms beal_iff_sete
#print axioms q1_fechada
#print axioms q2_de_flt
#print axioms q2_ate19
#print axioms q3_443_de_dm
#print axioms q4_pp4_de_dm
end ATK.BealProdutores931
