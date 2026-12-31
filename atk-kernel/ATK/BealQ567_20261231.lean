import ATK.BealProdutores931_20261231

-- Serve a: beal (Q5–Q7 do #931). Pontes publicadas como hipóteses, nunca axiomas. Sem baixa.

/-! # Beal Q5–Q7: subfamílias sob pontes publicadas e bloqueio mínimo

Q5 = um expoente 4 e dois primos ímpares distintos; Q6 = nenhum 4, dois primos iguais e um distinto;
Q7 = três primos ímpares distintos (`F5`, `F6`, `F7` de `ATK.BealProdutores931`).

Nenhuma subfamília de Q5–Q7 fecha incondicionalmente aqui. O que o kernel prova:

* `SomaZero p q r` = forma inteira com sinais `x^p + y^q + z^r ≠ 0` (x, y, z ≠ 0 dois a dois coprimos),
  que é a forma em que a literatura enuncia; `sem_of_odd_r`, `sem_of_odd_pq` e as permutações
  `somaZero_swap12/23` levam essa forma a TODAS as orientações naturais `Sem` com expoente par isolado.
* Q5: `q5_345` — as 6 orientações de `{3,4,5}` sob a ponte `PonteSS345` (Siksek–Stoll 2012).
* Q6: `q6_33q` — `(3,3,q)`, `(3,q,3)`, `(q,3,3)`, `q` primo em `[5, 10⁹]`, sob `Ponte33q` (Kraus;
  Chen–Siksek; Freitas e outros, ver survey arXiv:2412.11933); `q6_ds` — `{5,5,7}`, `{5,5,19}`, `{7,7,5}`
  sob `PonteDS` (Dahmen–Siksek 2014); `q6_pp3` — `(p,p,3)` em todas as orientações, `p ≥ 5` primo, sob
  `PonteDMCuboZ` (Darmon–Merel 1997, forma inteira).
* Q7: `q7_357` — as 6 orientações de `{3,5,7}` sob `Ponte357`, que vem de um preprint sem revisão
  (arXiv:2609.26996): NÃO_VERIFICADO, separado das outras.
* `familias_corretas`: as assinaturas usadas estão de fato em F5, F6, F7.
-/

namespace ATK.BealQ567
open ATK.BealProdutores931

/-- Forma inteira com sinais, sem solução primitiva não trivial. -/
def SomaZero (p q r : ℕ) : Prop :=
  ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → IsCoprime x y → IsCoprime x z → IsCoprime y z →
    x ^ p + y ^ q + z ^ r ≠ 0

variable {p q r : ℕ}

theorem somaZero_swap12 (h : SomaZero p q r) : SomaZero q p r :=
  fun x y z hx hy hz hxy hxz hyz he => h y x z hy hx hz hxy.symm hyz hxz (by linarith)

theorem somaZero_swap23 (h : SomaZero p q r) : SomaZero p r q :=
  fun x y z hx hy hz hxy hxz hyz he => h x z y hx hz hy hxz hxy hyz.symm (by linarith)

theorem sem_of_odd_r (hr : Odd r) (h : SomaZero p q r) : Sem p q r := by
  intro a b c ha hb hc hab hac hbc he
  have he' : (a : ℤ) ^ p + (b : ℤ) ^ q = (c : ℤ) ^ r := by exact_mod_cast he
  refine h a b (-c) (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')
    (neg_ne_zero.2 (by exact_mod_cast hc.ne')) (Nat.isCoprime_iff_coprime.2 hab)
    (Nat.isCoprime_iff_coprime.2 hac).neg_right (Nat.isCoprime_iff_coprime.2 hbc).neg_right ?_
  rw [hr.neg_pow]; linarith

theorem sem_of_odd_pq (hp : Odd p) (hq : Odd q) (h : SomaZero p q r) : Sem p q r := by
  intro a b c ha hb hc hab hac hbc he
  have he' : (a : ℤ) ^ p + (b : ℤ) ^ q = (c : ℤ) ^ r := by exact_mod_cast he
  refine h (-a) (-b) c (neg_ne_zero.2 (by exact_mod_cast ha.ne'))
    (neg_ne_zero.2 (by exact_mod_cast hb.ne')) (by exact_mod_cast hc.ne')
    (Nat.isCoprime_iff_coprime.2 hab).neg_left.neg_right (Nat.isCoprime_iff_coprime.2 hac).neg_left
    (Nat.isCoprime_iff_coprime.2 hbc).neg_left ?_
  rw [hp.neg_pow, hq.neg_pow]; linarith

/-- Três expoentes ímpares: todas as 6 orientações. -/
theorem seis_orient (hp : Odd p) (hq : Odd q) (hr : Odd r) (h : SomaZero p q r) :
    Sem p q r ∧ Sem q p r ∧ Sem p r q ∧ Sem r p q ∧ Sem q r p ∧ Sem r q p :=
  ⟨sem_of_odd_r hr h, sem_of_odd_r hr (somaZero_swap12 h), sem_of_odd_r hq (somaZero_swap23 h),
   sem_of_odd_r hq (somaZero_swap12 (somaZero_swap23 h)),
   sem_of_odd_r hp (somaZero_swap23 (somaZero_swap12 h)),
   sem_of_odd_r hp (somaZero_swap12 (somaZero_swap23 (somaZero_swap12 h)))⟩

/-- `(p,p,q)` ímpares: as 3 orientações. -/
theorem tres_orient (hp : Odd p) (hq : Odd q) (h : SomaZero p p q) :
    Sem p p q ∧ Sem p q p ∧ Sem q p p :=
  ⟨sem_of_odd_r hq h, sem_of_odd_r hp (somaZero_swap23 h),
   sem_of_odd_r hp (somaZero_swap12 (somaZero_swap23 h))⟩

/-! ## Pontes publicadas (hipóteses) -/

/-- Siksek–Stoll (Bull. LMS 2012): `x³ + y⁴ + z⁵ = 0` sem solução primitiva não trivial. -/
def PonteSS345 : Prop := SomaZero 3 4 5

/-- `x³ + y³ = zⁿ` para `n` primo em `[5, 10⁹]` (Kraus 1998; Chen–Siksek 2009; Freitas; survey
arXiv:2412.11933, tabela 1.1: `(3,3,n)`, `3 ≤ n ≤ 10⁹`). Forma fraca: só primos. -/
def Ponte33q : Prop := ∀ n : ℕ, n.Prime → 5 ≤ n → n ≤ 10 ^ 9 → SomaZero 3 3 n

/-- Dahmen–Siksek (Acta Arith. 2014): `x⁵ + y⁵ = z⁷`, `x⁵ + y⁵ = z¹⁹`, `x⁷ + y⁷ = z⁵`. -/
def PonteDS : Prop := SomaZero 5 5 7 ∧ SomaZero 5 5 19 ∧ SomaZero 7 7 5

/-- Darmon–Merel (1997) na forma inteira: `xᵖ + yᵖ = z³`, `p ≥ 5` primo. -/
def PonteDMCuboZ : Prop := ∀ n : ℕ, n.Prime → 5 ≤ n → SomaZero n n 3

/-- NÃO_VERIFICADO: preprint arXiv:2609.26996 (set/2026, sem revisão por pares): `x³ + y⁵ = z⁷`. -/
def Ponte357 : Prop := SomaZero 3 5 7

/-! ## Subfamílias -/

theorem q5_345 (h : PonteSS345) :
    Sem 3 4 5 ∧ Sem 4 3 5 ∧ Sem 3 5 4 ∧ Sem 5 3 4 ∧ Sem 4 5 3 ∧ Sem 5 4 3 := by
  have o3 : Odd 3 := by decide
  have o5 : Odd 5 := by decide
  have h435 := somaZero_swap12 h
  have h354 := somaZero_swap23 h
  have h453 := somaZero_swap23 h435
  exact ⟨sem_of_odd_r o5 h, sem_of_odd_r o5 h435, sem_of_odd_pq o3 o5 h354,
    sem_of_odd_pq o5 o3 (somaZero_swap12 h354), sem_of_odd_r o3 h453,
    sem_of_odd_r o3 (somaZero_swap12 h453)⟩

theorem q6_33q (h : Ponte33q) {n : ℕ} (hn : n.Prime) (h5 : 5 ≤ n) (h9 : n ≤ 10 ^ 9) :
    Sem 3 3 n ∧ Sem 3 n 3 ∧ Sem n 3 3 :=
  tres_orient (by decide) (hn.odd_of_ne_two (by omega)) (h n hn h5 h9)

theorem q6_ds (h : PonteDS) :
    (Sem 5 5 7 ∧ Sem 5 7 5 ∧ Sem 7 5 5) ∧ (Sem 5 5 19 ∧ Sem 5 19 5 ∧ Sem 19 5 5) ∧
    (Sem 7 7 5 ∧ Sem 7 5 7 ∧ Sem 5 7 7) :=
  ⟨tres_orient (by decide) (by decide) h.1, tres_orient (by decide) (by decide) h.2.1,
   tres_orient (by decide) (by decide) h.2.2⟩

theorem q6_pp3 (h : PonteDMCuboZ) {n : ℕ} (hn : n.Prime) (h5 : 5 ≤ n) :
    Sem n n 3 ∧ Sem n 3 n ∧ Sem 3 n n :=
  tres_orient (hn.odd_of_ne_two (by omega)) (by decide) (h n hn h5)

/-- NÃO_VERIFICADO (ponte de preprint). -/
theorem q7_357 (h : Ponte357) :
    Sem 3 5 7 ∧ Sem 5 3 7 ∧ Sem 3 7 5 ∧ Sem 7 3 5 ∧ Sem 5 7 3 ∧ Sem 7 5 3 :=
  seis_orient (by decide) (by decide) (by decide) h

/-- As assinaturas usadas estão nas famílias certas. -/
theorem familias_corretas :
    F5 3 4 5 ∧ F5 4 5 3 ∧ F6 3 3 5 ∧ F6 5 7 5 ∧ F6 7 7 5 ∧ F6 5 5 3 ∧ F7 3 5 7 := by
  norm_num [F5, F6, F7]

#print axioms somaZero_swap12
#print axioms somaZero_swap23
#print axioms sem_of_odd_r
#print axioms sem_of_odd_pq
#print axioms seis_orient
#print axioms tres_orient
#print axioms q5_345
#print axioms q6_33q
#print axioms q6_ds
#print axioms q6_pp3
#print axioms q7_357
#print axioms familias_corretas
end ATK.BealQ567
