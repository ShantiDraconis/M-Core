import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import ATK.BealFourFourTwo
import ATK.FermatRightTriangle

/-!
# ATK — Beal nas assinaturas `(4k, 2l, 4m)` e `(2k, 4l, 4m)` (redução do residual de O2)

Com `ATK.FermatRightTriangle.not_fourth_add_sq_eq_fourth` (`x⁴ + y² ≠ z⁴`, consequência de
`x⁴ − y⁴ ≠ z²`, provada aqui por descida), o kernel prova:

* `sem_solucao_424`: `4 ∣ x`, `2 ∣ y`, `4 ∣ z` ⇒ `aˣ + bʸ = cᶻ` sem solução (`a, b > 0`);
* `sem_solucao_244`: o caso simétrico `2 ∣ x`, `4 ∣ y`, `4 ∣ z`;
* `beal_iff_residual_descida`: `BealConjecture ↔ ExclusaoResidualDescida`, sem pontes.

Junto com `(4k, 4l, 2m)` (`ATK.BealFourFourTwo`, via `not_fermat_42` da Mathlib), as três posições
do expoente "2" ficam cobertas. Exemplos novos (mdc dos expoentes = 2, fora de todos os casos
anteriores): `(4, 6, 4)`, `(8, 10, 4)`, `(6, 4, 4)`, `(10, 4, 8)`.

Status: matemática clássica (Fermat); nova só a formalização. **O2 continua aberta.**
-/

namespace ATK.BealFermatDescent

open ATK.Conditional.Beal ATK.BealReduction ATK.BealPartial ATK.BealResidual
  ATK.BealFourFourTwo ATK.FermatRightTriangle

/-- **Sem solução** quando `4 ∣ x`, `2 ∣ y`, `4 ∣ z`. -/
theorem sem_solucao_424 {a b c x y z : ℕ} (hx : 4 ∣ x) (hy : 2 ∣ y) (hz : 4 ∣ z)
    (ha : 0 < a) (hb : 0 < b) : a ^ x + b ^ y ≠ c ^ z := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  obtain ⟨t, rfl⟩ := hz
  intro heq
  have hA : ((a : ℤ) ^ r) ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
  have hB : ((b : ℤ) ^ s) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
  have hZ : (a : ℤ) ^ (4 * r) + (b : ℤ) ^ (2 * s) = (c : ℤ) ^ (4 * t) := by
    exact_mod_cast heq
  have e1 : ((a : ℤ) ^ r) ^ 4 = (a : ℤ) ^ (4 * r) := by rw [← pow_mul, mul_comm r 4]
  have e2 : ((b : ℤ) ^ s) ^ 2 = (b : ℤ) ^ (2 * s) := by rw [← pow_mul, mul_comm s 2]
  have e3 : ((c : ℤ) ^ t) ^ 4 = (c : ℤ) ^ (4 * t) := by rw [← pow_mul, mul_comm t 4]
  exact not_fourth_add_sq_eq_fourth (z := (c : ℤ) ^ t) hA hB (by rw [e1, e2, e3]; exact hZ)

/-- **Sem solução** quando `2 ∣ x`, `4 ∣ y`, `4 ∣ z` (simétrico). -/
theorem sem_solucao_244 {a b c x y z : ℕ} (hx : 2 ∣ x) (hy : 4 ∣ y) (hz : 4 ∣ z)
    (ha : 0 < a) (hb : 0 < b) : a ^ x + b ^ y ≠ c ^ z := by
  intro heq
  exact sem_solucao_424 hy hx hz hb ha (by rw [add_comm]; exact heq)

/-- **Incondicional**: Beal para todo triplo com `4 ∣ x`, `2 ∣ y`, `4 ∣ z`. -/
theorem beal_424 {x y z : ℕ} (hx : 4 ∣ x) (hy : 2 ∣ y) (hz : 4 ∣ z) : BealFor x y z :=
  fun _ _ _ ha hb _ heq => absurd heq (sem_solucao_424 hx hy hz ha hb)

/-- **Incondicional**: Beal para todo triplo com `2 ∣ x`, `4 ∣ y`, `4 ∣ z`. -/
theorem beal_244 {x y z : ℕ} (hx : 2 ∣ x) (hy : 4 ∣ y) (hz : 4 ∣ z) : BealFor x y z :=
  fun _ _ _ ha hb _ heq => absurd heq (sem_solucao_244 hx hy hz ha hb)

/-- Residual após FLT(3), FLT(4), `(4,4,2)`, `(4,2,4)` e `(2,4,4)`. -/
def ExclusaoResidualDescida : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    ¬ 3 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 4 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ (4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z) → ¬ (4 ∣ x ∧ 2 ∣ y ∧ 4 ∣ z) → ¬ (2 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z) →
    Nat.Coprime a b → a ^ x + b ^ y ≠ c ^ z

theorem residual442_iff_descida : ExclusaoResidual442 ↔ ExclusaoResidualDescida := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 _ _ hab
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 hab
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 hab
    by_cases h424 : 4 ∣ x ∧ 2 ∣ y ∧ 4 ∣ z
    · exact sem_solucao_424 h424.1 h424.2.1 h424.2.2 ha hb
    by_cases h244 : 2 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z
    · exact sem_solucao_244 h244.1 h244.2.1 h244.2.2 ha hb
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab

/-- **Beal ⟺ residual reduzido** (incondicional, sem pontes). -/
theorem beal_iff_residual_descida : BealConjecture ↔ ExclusaoResidualDescida :=
  beal_iff_residual442.trans residual442_iff_descida

/-- Forma dois a dois coprima do residual reduzido. -/
def ExclusaoResidualDescidaPairwise : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    ¬ 3 ∣ Nat.gcd x (Nat.gcd y z) → ¬ 4 ∣ Nat.gcd x (Nat.gcd y z) →
    ¬ (4 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z) → ¬ (4 ∣ x ∧ 2 ∣ y ∧ 4 ∣ z) → ¬ (2 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z) →
    Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c → a ^ x + b ^ y ≠ c ^ z

theorem descida_iff_pairwise : ExclusaoResidualDescida ↔ ExclusaoResidualDescidaPairwise := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h1 h2 h5 hab _ _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h1 h2 h5 hab
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h1 h2 h5 hab heq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h1 h2 h5 hab
      (coprime_ac_de_ab (by omega) (by omega) heq hab)
      (coprime_bc_de_ab (by omega) (by omega) heq hab) heq

/-- **Beal ⟺ nenhuma solução dois a dois coprima no residual reduzido.** -/
theorem beal_iff_residual_descida_pairwise : BealConjecture ↔ ExclusaoResidualDescidaPairwise :=
  beal_iff_residual_descida.trans descida_iff_pairwise

/-- Instâncias: `(4, 6, 4)`, `(8, 10, 4)`, `(6, 4, 4)`, `(10, 4, 8)`. -/
theorem exemplos_descida :
    BealFor 4 6 4 ∧ BealFor 8 10 4 ∧ BealFor 6 4 4 ∧ BealFor 10 4 8 :=
  ⟨beal_424 (dvd_refl 4) ⟨3, rfl⟩ (dvd_refl 4),
    beal_424 ⟨2, rfl⟩ ⟨5, rfl⟩ (dvd_refl 4),
    beal_244 ⟨3, rfl⟩ (dvd_refl 4) (dvd_refl 4),
    beal_244 ⟨5, rfl⟩ (dvd_refl 4) ⟨2, rfl⟩⟩

/-- Esses triplos **não** eram cobertos por nenhum caso anterior (mdc = 2 e fora de `(4,4,2)`). -/
theorem exemplos_descida_novos :
    (¬ 3 ∣ Nat.gcd 4 (Nat.gcd 6 4) ∧ ¬ 4 ∣ Nat.gcd 4 (Nat.gcd 6 4) ∧
      ¬ (4 ∣ 4 ∧ 4 ∣ 6 ∧ 2 ∣ 4)) ∧
    (¬ 3 ∣ Nat.gcd 8 (Nat.gcd 10 4) ∧ ¬ 4 ∣ Nat.gcd 8 (Nat.gcd 10 4) ∧
      ¬ (4 ∣ 8 ∧ 4 ∣ 10 ∧ 2 ∣ 4)) ∧
    (¬ 3 ∣ Nat.gcd 6 (Nat.gcd 4 4) ∧ ¬ 4 ∣ Nat.gcd 6 (Nat.gcd 4 4) ∧
      ¬ (4 ∣ 6 ∧ 4 ∣ 4 ∧ 2 ∣ 4)) ∧
    (¬ 3 ∣ Nat.gcd 10 (Nat.gcd 4 8) ∧ ¬ 4 ∣ Nat.gcd 10 (Nat.gcd 4 8) ∧
      ¬ (4 ∣ 10 ∧ 4 ∣ 4 ∧ 2 ∣ 8)) := by
  decide


/-- Coprime factor extraction, including an explicit fourth-root
    witness assembled from the prime factorization. -/
theorem coprime_fourth_factor {d q a : ℕ} (hd : d ≠ 0) (hq : q ≠ 0)
    (hcop : d.Coprime q) (he : d*q = a^4) : ∃ t : ℕ, q = t^4 := by
  have hdiv : ∀ p : ℕ, 4 ∣ q.factorization p := by
    intro p
    by_cases hz : q.factorization p = 0
    · simp [hz]
    have hprime : p.Prime := by
      by_contra hp
      exact hz ((Nat.factorization_eq_zero_iff q p).mpr (Or.inl hp))
    have hpq : p ∣ q := by
      by_contra h
      exact hz (Nat.factorization_eq_zero_of_not_dvd h)
    have hpd : ¬ p ∣ d := by
      intro hp
      have hh := Nat.dvd_gcd hp hpq
      rw [hcop.gcd_eq_one] at hh
      exact hprime.not_dvd_one hh
    have h := congrArg (fun n : ℕ => n.factorization p) he
    rw [Nat.factorization_mul hd hq,Nat.factorization_pow,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpd,zero_add,Finsupp.smul_apply] at h
    exact ⟨a.factorization p,by simpa [nsmul_eq_mul] using h⟩
  refine ⟨∏ p ∈ q.factorization.support, p ^ (q.factorization p / 4), ?_⟩
  calc q = q.factorization.prod (fun p e => p^e) :=
      (Nat.prod_factorization_pow_eq_self hq).symm
    _ = ∏ p ∈ q.factorization.support, (p ^ (q.factorization p / 4))^4 := by
      unfold Finsupp.prod
      apply Finset.prod_congr rfl
      intro p _
      rw [←pow_mul,Nat.div_mul_cancel (hdiv p)]
    _ = _ := Finset.prod_pow _ _ _

/-- The genuine quotient of c^n-b^n by c-b, defined with no division. -/
def geometricDifference (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => c^n + b*geometricDifference b c n

theorem geometricDifference_factor {b c d : ℕ} (hc : c = b+d) (n : ℕ) :
    c^n = b^n + d*geometricDifference b c n := by
  induction n with
  | zero => simp [geometricDifference]
  | succ n ih =>
    rw [pow_succ,pow_succ,geometricDifference]
    calc c^n*c = c^n*b + d*c^n := by rw [hc]; ring
      _ = _ := by nth_rw 1 [ih]; ring

/-- On every modulus for which c and b coincide, the exact quotient
    reduces to n b^(n−1). This retains the exponent n, not a guessed residue. -/
theorem geometricDifference_mod {b c m : ℕ} (h : c ≡ b [MOD m]) (n : ℕ) :
    geometricDifference b c (n+1) ≡ (n+1)*b^n [MOD m] := by
  induction n with
  | zero => simp [geometricDifference,Nat.ModEq]
  | succ n ih =>
    rw [geometricDifference]
    have hh := (h.pow (n+1)).add ((Nat.ModEq.refl b).mul ih)
    convert hh using 1
    rw [pow_succ]
    ring

/-- Coprimality of the quotient with the difference when the prime
    exponent does not divide the difference. -/
theorem geometricDifference_coprime {b c d p : ℕ}
    (hc : c = b+d) (hbd : b.Coprime d) (hp : p.Prime) (hpd : ¬ p ∣ d) :
    d.Coprime (geometricDifference b c p) := by
  apply Nat.coprime_of_dvd
  intro l hl hld hlq
  have hmod : c ≡ b [MOD l] := by
    rw [hc,Nat.ModEq,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hld,add_zero,Nat.mod_mod]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hg := geometricDifference_mod hmod k
  have hpk : p = k+1 := hk
  rw [←hpk] at hg
  have hh : l ∣ p*b^k := by
    rw [Nat.dvd_iff_mod_eq_zero] at hlq ⊢
    change geometricDifference b c p % l = (p*b^k) % l at hg
    exact hg.symm.trans hlq
  rcases hl.dvd_mul.mp hh with hlp | hlb
  · rcases (Nat.dvd_prime hp).mp hlp with ho | heq
    · exact hl.ne_one ho
    · exact hpd (heq ▸ hld)
  · have h := Nat.dvd_gcd (hl.dvd_of_dvd_pow hlb) hld
    rw [hbd.gcd_eq_one] at h
    exact hl.not_dvd_one h

#print axioms coprime_fourth_factor
#print axioms geometricDifference_factor
#print axioms geometricDifference_mod
#print axioms geometricDifference_coprime


theorem odd_square_mod4 (b : ℕ) (hb : b%2=1) : b^2 ≡ 1 [MOD 4] := by
  change b^2%4 = 1%4
  rw [Nat.pow_mod]
  have h : b%4=1 ∨ b%4=3 := by omega
  rcases h with h | h <;> rw [h] <;> decide

theorem odd_power_mod4 (b n : ℕ) (hb : b%2=1) (hn : n%2=1) :
    b^n ≡ b [MOD 4] := by
  have h : n = 2*(n/2)+1 := by omega
  rw [h,pow_succ,pow_mul]
  simpa using ((odd_square_mod4 b hb).pow (n/2)).mul (Nat.ModEq.refl b)

theorem even_fourth_mod4 (a : ℕ) (ha : a%2=0) : a^4%4=0 := by
  rw [Nat.pow_mod]
  have h : a%4=0 ∨ a%4=2 := by omega
  rcases h with h | h <;> rw [h] <;> decide

theorem fourth_mod4 (a : ℕ) : a^4%4=0 ∨ a^4%4=1 := by
  rw [Nat.pow_mod]
  have h : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- A whole Q4 subfamily is impossible: with p≡3 mod4 and even fourth
    base, a primitive difference of p-th powers can only occur when
    the exponent prime p divides that base. No modularity hypothesis. -/
theorem q4_even_fourth_prime_forces_divisibility
    {a b c p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime)
    (hp4 : p%4=3) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^p=c^p) : p ∣ a := by
  by_contra hpa
  have hp2 : p%2=1 := by omega
  have hb2 : b%2=1 := by
    by_contra hn
    have h2b : 2∣b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h2a : 2∣a := Nat.dvd_iff_mod_eq_zero.mpr ha2
    have hg := Nat.dvd_gcd h2a h2b
    rw [hab.gcd_eq_one] at hg
    norm_num at hg
  have hc2 : c%2=1 := by
    have hh := congrArg (fun n : ℕ => n%2) heq
    rw [Nat.add_mod,Nat.pow_mod a 4,Nat.pow_mod b p,Nat.pow_mod c p,ha2,hb2] at hh
    by_contra hn
    have hc0 : c%2=0 := by omega
    rw [hc0,zero_pow hp.ne_zero] at hh
    norm_num at hh
  have hbc := coprime_bc_de_ab (show 0<p from hp.pos) hp.pos heq hab
  have hlt : b<c := by
    by_contra hn
    have hh := Nat.pow_le_pow_left (show c≤b by omega) p
    have hpos : 0<a^4 := by positivity
    omega
  set d := c-b with hd
  have hcd : c=b+d := by omega
  have hd0 : d≠0 := by omega
  have hbd : b.Coprime d := by
    apply Nat.coprime_add_self_right.mp
    rw [add_comm d b,←hcd]
    exact hbc
  have he : d*geometricDifference b c p = a^4 := by
    have hg := geometricDifference_factor hcd p
    omega
  have hpd : ¬p∣d := by
    intro h
    apply hpa
    apply hp.dvd_of_dvd_pow (n:=4)
    rw [←he]
    exact dvd_mul_of_dvd_left h _
  have hq0 : geometricDifference b c p ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact (pow_ne_zero _ ha.ne') he.symm
  have hcop := geometricDifference_coprime hcd hbd hp hpd
  obtain ⟨t,ht⟩ := coprime_fourth_factor hd0 hq0 hcop he
  have hEq4 := congrArg (fun n : ℕ => n%4) heq
  rw [Nat.add_mod,even_fourth_mod4 a ha2,zero_add,Nat.mod_mod] at hEq4
  have hpow : b^p ≡ c^p [MOD 4] := hEq4
  have hcb : c ≡ b [MOD 4] :=
    ((odd_power_mod4 c p hc2 hp2).symm.trans hpow.symm).trans (odd_power_mod4 b p hb2 hp2)
  let k := p/2
  have hk : p = 2*k+1 := by dsimp [k]; omega
  have hG := geometricDifference_mod hcb (2*k)
  rw [←hk] at hG
  have hbpow : b^(2*k) ≡ 1 [MOD 4] := by
    rw [pow_mul]
    simpa using (odd_square_mod4 b hb2).pow k
  have hG2 : geometricDifference b c p ≡ p [MOD 4] := by
    apply hG.trans
    simpa using (Nat.ModEq.refl p).mul hbpow
  change geometricDifference b c p %4 = p%4 at hG2
  rw [hp4,ht] at hG2
  rcases fourth_mod4 t with h | h <;> omega

/-- The exact cubic instance, including the missing even-fourth branch:
    every primitive solution a^4+b^3=c^3 with even a has 6∣a. -/
theorem q4_even_fourth_cubic_forces_six {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) : 6∣a := by
  have h3 := q4_even_fourth_prime_forces_divisibility ha hb (by decide : Nat.Prime 3)
    (by decide : 3%4=3) ha2 hab heq
  exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_iff_mod_eq_zero.mpr ha2) h3

#print axioms q4_even_fourth_prime_forces_divisibility
#print axioms q4_even_fourth_cubic_forces_six


/-- Transport the prime-divisibility obstruction to all original
    exponents divisible by the reduced signature (4,p,p). -/
theorem q4_divisible_signature_forces_prime
    {a b c x y z p : ℕ} (ha : 0<a) (hb : 0<b)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hp : p.Prime) (hp4 : p%4=3) (haeven : 2∣a)
    (h4x : 4∣x) (hpy : p∣y) (hpz : p∣z)
    (hab : a.Coprime b) (heq : a^x+b^y=c^z) : p∣a := by
  obtain ⟨r,hr⟩ := h4x
  obtain ⟨u,hu⟩ := hpy
  obtain ⟨v,hv⟩ := hpz
  have hr0 : r≠0 := by intro h; rw [h,mul_zero] at hr; omega
  have hA2 : (a^r)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hr0,Nat.zero_mod]
  have hnew : (a^r)^4+(b^u)^p=(c^v)^p := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm r 4,mul_comm u p,mul_comm v p,←hr,←hu,←hv]
    exact heq
  exact hp.dvd_of_dvd_pow (q4_even_fourth_prime_forces_divisibility
    (pow_pos ha _) (pow_pos hb _) hp hp4 hA2 (Nat.Coprime.pow _ _ hab) hnew)

/-- Actual prime-support restrictions on the original six parameters,
    including the symmetric position of the fourth-power summand. -/
def Q4PrimeRestriction (a b x y z : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p%4=3 →
    ((4∣x ∧ p∣y ∧ p∣z ∧ 2∣a) → p∣a) ∧
    ((4∣y ∧ p∣x ∧ p∣z ∧ 2∣b) → p∣b)

theorem q4_prime_restriction_of_solution
    {a b c x y z : ℕ} (ha : 0<a) (hb : 0<b)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (heq : a^x+b^y=c^z) : Q4PrimeRestriction a b x y z := by
  intro p hp hp4
  constructor
  · rintro ⟨h4x,hpy,hpz,h2⟩
    exact q4_divisible_signature_forces_prime ha hb hx hy hz hp hp4 h2 h4x hpy hpz hab heq
  · rintro ⟨h4y,hpx,hpz,h2⟩
    exact q4_divisible_signature_forces_prime hb ha hy hx hz hp hp4 h2 h4y hpx hpz hab.symm
      (by rw [add_comm]; exact heq)

/-- Exact smaller residual of the original Beal consumer, with an
    unconditional Q4 prime-support restriction. -/
def ExclusaoResidualDescidaQ4Filtered : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z → a^x+b^y ≠ c^z

theorem residual_descida_iff_q4_filtered :
    ExclusaoResidualDescida ↔ ExclusaoResidualDescidaQ4Filtered := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab heq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab
      (q4_prime_restriction_of_solution ha hb (by omega) (by omega) (by omega) hab heq) heq

theorem beal_iff_q4_filtered :
    BealConjectureQ ↔ ExclusaoResidualDescidaQ4Filtered :=
  ATK.Conditional.Beal.beal_iff_classical.trans
    (beal_iff_residual_descida.trans residual_descida_iff_q4_filtered)

#print axioms q4_divisible_signature_forces_prime
#print axioms q4_prime_restriction_of_solution
#print axioms residual_descida_iff_q4_filtered
#print axioms beal_iff_q4_filtered

end ATK.BealFermatDescent

#print axioms ATK.BealFermatDescent.sem_solucao_424
#print axioms ATK.BealFermatDescent.sem_solucao_244
#print axioms ATK.BealFermatDescent.beal_424
#print axioms ATK.BealFermatDescent.beal_244
#print axioms ATK.BealFermatDescent.residual442_iff_descida
#print axioms ATK.BealFermatDescent.beal_iff_residual_descida
#print axioms ATK.BealFermatDescent.descida_iff_pairwise
#print axioms ATK.BealFermatDescent.beal_iff_residual_descida_pairwise
#print axioms ATK.BealFermatDescent.exemplos_descida
#print axioms ATK.BealFermatDescent.exemplos_descida_novos
namespace ATK.BealFermatDescent

theorem cube_mod_three (n : ℕ) : n^3 % 3 = n % 3 := by
  rw [Nat.pow_mod]
  have h : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases h with h|h|h <;> rw [h]

theorem q4_cubic_exact_parameters {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0)
    (hab : a.Coprime b) (heq : a^4+b^3=c^3) :
    ∃ r s : ℕ, 0<r ∧ 0<s ∧
      c=b+27*r^4 ∧ c^2+c*b+b^2=3*s^4 ∧ a=3*r*s := by
  have hp : Nat.Prime 3 := by decide
  have h3a := q4_even_fourth_prime_forces_divisibility ha hb hp
    (by decide : 3%4=3) ha2 hab heq
  obtain ⟨A,hA⟩ := h3a
  have h3b : ¬ 3∣b := by
    intro h
    have hh := Nat.dvd_gcd (show 3∣a from ⟨A,hA⟩) h
    rw [hab.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have hcmod : c%3=b%3 := by
    have h := congrArg (fun n : ℕ => n%3) heq
    rw [Nat.add_mod,Nat.pow_mod a 4,Nat.dvd_iff_mod_eq_zero.mp (show 3∣a from ⟨A,hA⟩),
      cube_mod_three b,cube_mod_three c] at h
    simpa using h.symm
  have hlt : b<c := by
    by_contra hn
    have h := Nat.pow_le_pow_left (show c≤b by omega) 3
    have hpos : 0<a^4 := by positivity
    omega
  set d := c-b with hd
  have hcd : c=b+d := by omega
  have hd3 : 3∣d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h := hcmod
    rw [hcd,Nat.add_mod] at h
    omega
  obtain ⟨k,hk⟩ := hd3
  have hck : c=b+3*k := by omega
  have hk0 : 0<k := by omega
  let q := b^2+3*b*k+3*k^2
  have hq0 : 0<q := by dsimp [q]; positivity
  have hq : c^2+c*b+b^2=3*q := by rw [hck]; dsimp [q]; ring
  have hgroup : k*q=9*A^4 := by
    have h := heq
    rw [hA,hck] at h
    dsimp [q]
    nlinarith
  have hq3 : ¬ 3∣q := by
    rw [Nat.dvd_iff_mod_eq_zero]
    change (b^2+3*b*k+3*k^2)%3 ≠ 0
    have hb3 : b%3=1 ∨ b%3=2 := by
      rw [Nat.dvd_iff_mod_eq_zero] at h3b
      omega
    have h1 : (3*b*k)%3=0 := Nat.dvd_iff_mod_eq_zero.mp ⟨b*k,by ring⟩
    have h2 : (3*k^2)%3=0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right 3 _)
    rw [Nat.add_mod (b^2+3*b*k) (3*k^2),h2,add_zero,Nat.mod_mod,
      Nat.add_mod (b^2) (3*b*k),h1,add_zero,Nat.mod_mod,Nat.pow_mod]
    rcases hb3 with h|h <;> simp [h]
  have hk9 : 9∣k := by
    have hk3 : 3∣k := by
      have h : 3∣k*q := by rw [hgroup]; exact ⟨3*A^4,by ring⟩
      exact (hp.dvd_mul.mp h).resolve_right hq3
    obtain ⟨j,hj⟩ := hk3
    have h : j*q=3*A^4 := by
      rw [hj] at hgroup
      nlinarith
    have hj3 : 3∣j := by
      have hh : 3∣j*q := by rw [h]; exact dvd_mul_right 3 _
      exact (hp.dvd_mul.mp hh).resolve_right hq3
    obtain ⟨l,hl⟩ := hj3
    exact ⟨l,by rw [hj,hl]; ring⟩
  obtain ⟨l,hl⟩ := hk9
  have hl0 : 0<l := by omega
  have hprod : l*q=A^4 := by
    rw [hl] at hgroup
    nlinarith
  have hbc := ATK.BealReduction.coprime_bc_de_ab (by decide : 0 < 3) (by decide : 0 < 3) heq hab
  have hlq : l.Coprime q := by
    apply Nat.coprime_of_dvd
    intro p hp hpl hpq
    have hpk : p∣k := by rw [hl]; exact dvd_mul_of_dvd_right hpl _
    have hp3k : p∣3*k := dvd_mul_of_dvd_right hpk _
    have hpbsq : p∣b^2 := by
      have h1 : p∣3*b*k := dvd_mul_of_dvd_right hpk _
      have h2 : p∣3*k^2 := dvd_mul_of_dvd_right (dvd_pow hpk (by decide : 2≠0)) _
      have hh : p∣3*b*k+3*k^2 := dvd_add h1 h2
      have he : q=b^2+(3*b*k+3*k^2) := by dsimp [q]; ring
      rw [he] at hpq
      exact (Nat.dvd_add_iff_left hh).mpr hpq
    have hpb := hp.dvd_of_dvd_pow hpbsq
    have hpc : p∣c := by rw [hck]; exact dvd_add hpb hp3k
    have hh := Nat.dvd_gcd hpb hpc
    rw [hbc.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  obtain ⟨s,hs⟩ := coprime_fourth_factor hl0.ne' hq0.ne' hlq hprod
  obtain ⟨r,hr⟩ := coprime_fourth_factor hq0.ne' hl0.ne' hlq.symm (by rw [mul_comm]; exact hprod)
  have hr0 : 0<r := by
    by_contra h
    have hz : r=0 := by omega
    simp [hz] at hr
    omega
  have hs0 : 0<s := by
    by_contra h
    have hz : s=0 := by omega
    simp [hz] at hs
    omega
  have hApow : (r*s)^4=A^4 := by rw [mul_pow,←hr,←hs,hprod]
  have hAe : A=r*s := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh := Nat.pow_lt_pow_left h (by decide : 4≠0)
      omega
    · have hh := Nat.pow_lt_pow_left h (by decide : 4≠0)
      omega
  refine ⟨r,s,hr0,hs0,?_,?_,?_⟩
  · rw [hck,hl,hr]; ring
  · rw [hq,hs]
  · rw [hA,hAe]; ring

#print axioms q4_cubic_exact_parameters
end ATK.BealFermatDescent

namespace ATK.BealFermatDescent

/-- Exact values, not a boolean encoding: the cubic branch is parameterized by
    two positive fourth roots, with the 3-adic factors fixed independently. -/
def CubicExactParameters (a b c : ℕ) : Prop :=
  ∃ r s : ℕ, 0<r ∧ 0<s ∧
    c=b+27*r^4 ∧ c^2+c*b+b^2=3*s^4 ∧ a=3*r*s

theorem q4_cubic_exact_iff {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b) :
    a^4+b^3=c^3 ↔ CubicExactParameters a b c := by
  constructor
  · exact q4_cubic_exact_parameters ha hb ha2 hab
  · rintro ⟨r,s,_,_,hc,hq,hA⟩
    have hfact : c^3=b^3+(27*r^4)*(c^2+c*b+b^2) := by rw [hc]; ring
    rw [hfact,hq,hA]
    ring

theorem cubic_exact_defect {a b c : ℕ} (h : CubicExactParameters a b c) :
    ∃ r s : ℕ, 0<r ∧ 0<s ∧
      a=3*r*s ∧ c=b+27*r^4 ∧ s^4=b^2+27*b*r^4+243*r^8 := by
  obtain ⟨r,s,hr,hs,hc,hq,ha⟩ := h
  refine ⟨r,s,hr,hs,ha,hc,?_⟩
  rw [hc] at hq
  nlinarith

/-- Transport the exact values to arbitrary original exponents in this
    signature, without using a conjecture as an assumption. -/
theorem q4_cubic_signature_exact
    {a b c u v w : ℕ} (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (haeven : 2∣a) (hab : a.Coprime b)
    (heq : a^(4*u)+b^(3*v)=c^(3*w)) :
    CubicExactParameters (a^u) (b^v) (c^w) := by
  have hA2 : (a^u)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hu.ne',Nat.zero_mod]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact heq
  exact q4_cubic_exact_parameters (pow_pos ha _) (pow_pos hb _) hA2 (Nat.Coprime.pow _ _ hab) hnew


/-- Exact even branch: the difference is a fourth power times 432, not merely
    a multiple of 27. The surviving square-quartic equation is explicit. -/
theorem q4_cubic_even_exact {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) :
    ∃ u s : ℕ, 0<u ∧ 0<s ∧ s.Coprime 6 ∧
      a=6*u*s ∧ c=b+432*u^4 ∧ s^4=b^2+432*b*u^4+62208*u^8 := by
  obtain ⟨r,s,hr,hs,hA,hC,hS⟩ := cubic_exact_defect
    (q4_cubic_exact_parameters ha hb ha2 hab heq)
  have hb2 : b%2=1 := by
    by_contra hn
    have h2b : 2∣b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h2a : 2∣a := Nat.dvd_iff_mod_eq_zero.mpr ha2
    have h := Nat.dvd_gcd h2a h2b
    rw [hab.gcd_eq_one] at h
    norm_num at h
  have hc2 : c%2=1 := by
    have h := congrArg (fun n : ℕ => n%2) heq
    rw [Nat.add_mod,Nat.pow_mod a 4,Nat.pow_mod b 3,Nat.pow_mod c 3,ha2,hb2] at h
    by_contra hn
    have hc0 : c%2=0 := by omega
    rw [hc0] at h
    norm_num at h
  have hr2 : r%2=0 := by
    have h := congrArg (fun n : ℕ => n%2) hC
    rw [hc2,Nat.add_mod,Nat.mul_mod 27 (r^4),Nat.pow_mod,hb2] at h
    by_contra hn
    have h1 : r%2=1 := by omega
    rw [h1] at h
    norm_num at h
  obtain ⟨u,hu⟩ := Nat.dvd_iff_mod_eq_zero.mpr hr2
  have hu0 : 0<u := by omega
  have hC' : c=b+432*u^4 := by rw [hC,hu]; ring
  have hS' : s^4=b^2+432*b*u^4+62208*u^8 := by rw [hS,hu]; ring
  have hs2 : s%2=1 := by
    have h := congrArg (fun n : ℕ => n%2) hS'
    rw [Nat.pow_mod s 4,Nat.add_mod (b^2+432*b*u^4) (62208*u^8),
      Nat.add_mod (b^2) (432*b*u^4),Nat.pow_mod b 2,hb2] at h
    have h1 : (432*b*u^4)%2=0 := Nat.dvd_iff_mod_eq_zero.mp ⟨216*b*u^4,by ring⟩
    have h2 : (62208*u^8)%2=0 := Nat.dvd_iff_mod_eq_zero.mp ⟨31104*u^8,by ring⟩
    rw [h1,h2] at h
    by_contra hn
    have h0 : s%2=0 := by omega
    rw [h0] at h
    norm_num at h
  have h3b : ¬ 3∣b := by
    intro h
    have ha3 : 3∣a := ⟨r*s,by rw [hA]; ring⟩
    have hh := Nat.dvd_gcd ha3 h
    rw [hab.gcd_eq_one] at hh
    norm_num at hh
  have h3s : ¬3∣s := by
    intro h
    have h' := congrArg (fun n : ℕ => n%3) hS'
    rw [Nat.pow_mod s 4,Nat.dvd_iff_mod_eq_zero.mp h,Nat.add_mod (b^2+432*b*u^4) (62208*u^8),
      Nat.add_mod (b^2) (432*b*u^4),Nat.pow_mod b 2] at h'
    have h1 : (432*b*u^4)%3=0 := Nat.dvd_iff_mod_eq_zero.mp ⟨144*b*u^4,by ring⟩
    have h2 : (62208*u^8)%3=0 := Nat.dvd_iff_mod_eq_zero.mp ⟨20736*u^8,by ring⟩
    rw [h1,h2] at h'
    have hb3 : b%3=1 ∨ b%3=2 := by
      rw [Nat.dvd_iff_mod_eq_zero] at h3b
      omega
    rcases hb3 with h|h <;> rw [h] at h' <;> norm_num at h'
  have hcop : s.Coprime 6 := by
    apply Nat.coprime_of_dvd
    intro p hp hps hp6
    have hh := hp.dvd_mul.mp (show p∣2*3 from hp6)
    rcases hh with h | h
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h with hh|hh
      · exact hp.ne_one hh
      · rw [hh,Nat.dvd_iff_mod_eq_zero] at hps
        omega
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h with hh|hh
      · exact hp.ne_one hh
      · exact h3s (hh ▸ hps)
  refine ⟨u,s,hu0,hs,hcop,?_,hC',hS'⟩
  rw [hA,hu]
  ring

#print axioms q4_cubic_even_exact

/-- Exact numerical divisor 432 on the actual positive primitive branch. -/
theorem q4_cubic_difference_432 {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) : 432∣c-b := by
  obtain ⟨u,s,_,_,_,_,hC,_⟩ := q4_cubic_even_exact ha hb ha2 hab heq
  exact ⟨u^4,by rw [hC]; omega⟩

#print axioms q4_cubic_difference_432

/-- Exact values replace the earlier unrefined parameter requirement on the
    original cubic branch, with explicit positivity and coprimality. -/
def CubicEvenExactParameters (a b c : ℕ) : Prop :=
  ∃ u s : ℕ, 0<u ∧ 0<s ∧ s.Coprime 6 ∧
    a=6*u*s ∧ c=b+432*u^4 ∧ s^4=b^2+432*b*u^4+62208*u^8

theorem q4_cubic_even_iff {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b) :
    a^4+b^3=c^3 ↔ CubicEvenExactParameters a b c := by
  constructor
  · exact q4_cubic_even_exact ha hb ha2 hab
  · rintro ⟨u,s,_,_,_,hA,hC,hS⟩
    have hq : c^2+c*b+b^2=3*s^4 := by rw [hC,hS]; ring
    have hfact : c^3=b^3+(432*u^4)*(c^2+c*b+b^2) := by rw [hC]; ring
    rw [hfact,hq,hA]
    ring

theorem q4_cubic_even_signature_exact
    {a b c u v w : ℕ} (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (haeven : 2∣a) (hab : a.Coprime b)
    (heq : a^(4*u)+b^(3*v)=c^(3*w)) :
    CubicEvenExactParameters (a^u) (b^v) (c^w) := by
  have hA2 : (a^u)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hu.ne',Nat.zero_mod]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact heq
  exact q4_cubic_even_exact (pow_pos ha _) (pow_pos hb _) hA2 (Nat.Coprime.pow _ _ hab) hnew

#print axioms q4_cubic_even_iff
#print axioms q4_cubic_even_signature_exact


theorem q4_cubic_nonsquare_three_support {p a b c : ℕ}
    (hp : p.Prime) (hns : ∀ t : ZMod p, t^2 ≠ 3)
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) : ¬p∣b ∧ ¬p∣c := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,s,_,_,_,hA,hC,hS⟩ := q4_cubic_even_exact ha hb ha2 hab heq
  have hC' : (c : ZMod p)=(b : ZMod p)+432*(u : ZMod p)^4 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hC
  have hS' : (s : ZMod p)^4=(b : ZMod p)^2+432*(b : ZMod p)*(u : ZMod p)^4+
      62208*(u : ZMod p)^8 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ZMod p)) hS
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    apply hns 0
    rw [h]
    ring
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    apply hns 1
    calc (1 : ZMod p)^2 = 1 := by ring
      _ = 3 := by linear_combination -h
  have h144 : (144 : ZMod p) ≠ 0 := by
    have hh : (144 : ZMod p) = 2^4*3^2 := by norm_num
    rw [hh]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have obstruction (hu : (u : ZMod p) ≠ 0)
      (hpow : (s : ZMod p)^4=62208*(u : ZMod p)^8) : False := by
    have hd : (144*(u : ZMod p)^4) ≠ 0 := mul_ne_zero h144 (pow_ne_zero _ hu)
    apply hns ((s : ZMod p)^2/(144*(u : ZMod p)^4))
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ hd)).mpr
    calc ((s : ZMod p)^2)^2 = (s : ZMod p)^4 := by ring
      _ = 62208*(u : ZMod p)^8 := hpow
      _ = 3*(144*(u : ZMod p)^4)^2 := by ring
  have hbN : ¬p∣b := by
    intro hpb
    have hbz : (b : ZMod p)=0 := (ZMod.natCast_eq_zero_iff b p).mpr hpb
    have hu : (u : ZMod p) ≠ 0 := by
      intro huz
      have hpu : p∣u := (ZMod.natCast_eq_zero_iff u p).mp huz
      have hpa : p∣a := by
        rw [hA]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpu _) _
      have h := Nat.dvd_gcd hpa hpb
      rw [hab.gcd_eq_one] at h
      exact hp.not_dvd_one h
    exact obstruction hu (by simpa [hbz] using hS')
  refine ⟨hbN,?_⟩
  intro hpc
  have hcz : (c : ZMod p)=0 := (ZMod.natCast_eq_zero_iff c p).mpr hpc
  have hu : (u : ZMod p) ≠ 0 := by
    intro huz
    have hbz : (b : ZMod p)=0 := by simpa [huz,hcz] using hC'.symm
    exact hbN ((ZMod.natCast_eq_zero_iff b p).mp hbz)
  have hbneg : (b : ZMod p) = -432*(u : ZMod p)^4 := by
    linear_combination -hC' + hcz
  rw [hbneg] at hS'
  apply obstruction hu
  calc (s : ZMod p)^4 =
      (-432*(u : ZMod p)^4)^2+432*(-432*(u : ZMod p)^4)*(u : ZMod p)^4+
        62208*(u : ZMod p)^8 := hS'
    _ = 62208*(u : ZMod p)^8 := by ring

#print axioms q4_cubic_nonsquare_three_support

theorem q4_cubic_forbidden_5_7 {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (heq : a^4+b^3=c^3) : ¬5∣b ∧ ¬5∣c ∧ ¬7∣b ∧ ¬7∣c := by
  have h5 := q4_cubic_nonsquare_three_support (by decide : Nat.Prime 5)
    (by decide : ∀ t : ZMod 5, t^2 ≠ 3) ha hb ha2 hab heq
  have h7 := q4_cubic_nonsquare_three_support (by decide : Nat.Prime 7)
    (by decide : ∀ t : ZMod 7, t^2 ≠ 3) ha hb ha2 hab heq
  exact ⟨h5.1,h5.2,h7.1,h7.2⟩
#print axioms q4_cubic_forbidden_5_7

/-- Every prime for which 3 is a quadratic nonresidue is excluded
    from both cubic bases on the genuine primitive even-fourth branch. -/
def CubicNonresidueSupport (b c : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (∀ t : ZMod p, t^2 ≠ 3) → ¬p∣b ∧ ¬p∣c

theorem q4_cubic_signature_nonresidue_support
    {a b c u v w : ℕ} (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (haeven : 2∣a) (hab : a.Coprime b)
    (heq : a^(4*u)+b^(3*v)=c^(3*w)) :
    CubicNonresidueSupport (b^v) (c^w) := by
  have hA2 : (a^u)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hu.ne',Nat.zero_mod]
  have hnew : (a^u)^4+(b^v)^3=(c^w)^3 := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm u 4,mul_comm v 3,mul_comm w 3]
    exact heq
  intro p hp hns
  exact q4_cubic_nonsquare_three_support hp hns
    (pow_pos ha _) (pow_pos hb _) hA2 (Nat.Coprime.pow _ _ hab) hnew

#print axioms q4_cubic_signature_nonresidue_support

def Q4CubicExactRestriction (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ 2∣a) →
      (CubicEvenExactParameters (a^u) (b^v) (c^w) ∧ CubicNonresidueSupport (b^v) (c^w))) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ 2∣b) →
      (CubicEvenExactParameters (b^u) (a^v) (c^w) ∧ CubicNonresidueSupport (a^v) (c^w)))

theorem q4_cubic_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (heq : a^x+b^y=c^z) :
    Q4CubicExactRestriction a b c x y z := by
  intro u v w hu
  constructor
  · rintro ⟨hx,hy,hz,h2⟩
    have hnew : a^(4*u)+b^(3*v)=c^(3*w) := by rw [←hx,←hy,←hz]; exact heq
    exact ⟨q4_cubic_even_signature_exact ha hb hu h2 hab hnew,
      q4_cubic_signature_nonresidue_support ha hb hu h2 hab hnew⟩
  · rintro ⟨hy,hx,hz,h2⟩
    have hnew : b^(4*u)+a^(3*v)=c^(3*w) := by rw [←hx,←hy,←hz,add_comm]; exact heq
    exact ⟨q4_cubic_even_signature_exact hb ha hu h2 hab.symm hnew,
      q4_cubic_signature_nonresidue_support hb ha hu h2 hab.symm hnew⟩

/-- The previous residual with actual numerical constraints replacing
    a branch-independent exclusion obligation. -/
def ExclusaoResidualDescidaQ4Exact : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_q4_iff_exact :
    ExclusaoResidualDescidaQ4Filtered ↔ ExclusaoResidualDescidaQ4Exact := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime heq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime
      (q4_cubic_restriction_of_solution ha hb hab heq) heq

#print axioms q4_cubic_exact_iff
#print axioms cubic_exact_defect
#print axioms q4_cubic_signature_exact
#print axioms q4_cubic_restriction_of_solution
#print axioms residual_q4_iff_exact

/-! Stronger nonresidue restriction from the parallel certified branch; the earlier classical restriction is retained verbatim. -/

def Q4CubicExactRestrictionNonresidue (a b c x y z : ℕ) : Prop :=
  ∀ u v w : ℕ, 0<u →
    ((x=4*u ∧ y=3*v ∧ z=3*w ∧ 2∣a) →
      (CubicEvenExactParameters (a^u) (b^v) (c^w) ∧ CubicNonresidueSupport (b^v) (c^w))) ∧
    ((y=4*u ∧ x=3*v ∧ z=3*w ∧ 2∣b) →
      (CubicEvenExactParameters (b^u) (a^v) (c^w) ∧ CubicNonresidueSupport (a^v) (c^w)))

theorem q4_cubic_restriction_of_solutionNonresidue {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (heq : a^x+b^y=c^z) :
    Q4CubicExactRestrictionNonresidue a b c x y z := by
  intro u v w hu
  constructor
  · rintro ⟨hx,hy,hz,h2⟩
    have hnew : a^(4*u)+b^(3*v)=c^(3*w) := by rw [←hx,←hy,←hz]; exact heq
    exact ⟨q4_cubic_even_signature_exact ha hb hu h2 hab hnew,
      q4_cubic_signature_nonresidue_support ha hb hu h2 hab hnew⟩
  · rintro ⟨hy,hx,hz,h2⟩
    have hnew : b^(4*u)+a^(3*v)=c^(3*w) := by rw [←hx,←hy,←hz,add_comm]; exact heq
    exact ⟨q4_cubic_even_signature_exact hb ha hu h2 hab.symm hnew,
      q4_cubic_signature_nonresidue_support hb ha hu h2 hab.symm hnew⟩

/-- The previous residual with actual numerical constraints replacing
    a branch-independent exclusion obligation. -/
def ExclusaoResidualDescidaQ4ExactNonresidue : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionNonresidue a b c x y z → a^x+b^y ≠ c^z

theorem residual_q4_iff_exactNonresidue :
    ExclusaoResidualDescidaQ4Filtered ↔ ExclusaoResidualDescidaQ4ExactNonresidue := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime heq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime
      (q4_cubic_restriction_of_solutionNonresidue ha hb hab heq) heq

#print axioms q4_cubic_restriction_of_solutionNonresidue
#print axioms residual_q4_iff_exactNonresidue

end ATK.BealFermatDescent
