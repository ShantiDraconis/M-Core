# Linha BEAL: próximos passos terminais (08/12/2026). Todo o Lean abaixo está NÃO COMPILADO (alvo v4.34.1)
O2 continua OPEN_MATH. Nada aqui a fecha. Contagens: script sobre expoentes em 3..200 (7.762.392 triplos), fora do kernel.

## Já existe (não refazer)
- Residual: `ATK/BealCompleto.lean:34-42`. Só exclui Darmon–Merel (DM) na posição `z` (`2∣z` ou `3∣z`, com `mdc(x,y)`).
- DM positivo `ATK/BealDarmonMerel.lean:42-52`; redução a primos `DarmonMerelReducao.lean`; n=6 em `DarmonMerelSeis.lean` (`dmSq_seis`).
- (6,6,2) `BealSeisSeisDois.lean`; (4,4,2),(4,2,4),(2,4,4) `BealFourFourTwo/BealFermatDescent`; paridade e mod 4/8 `BealFiltros.lean:55,124`.
- Não achei por grep: forma de diferença de DM, `x³+y³=2z³`, nem a família (2,6,6).

## Passo 1: DM na posição de base (condicional; pequeno; maior ganho no residual)
Fonte: Darmon–Merel 1997 vale em ℤ; para n ímpar, `Bⁿ+(−A)ⁿ=Cᵏ` dá a diferença (k=2: n≥5; k=3: n≥5, usa BCDT).
Depende de: `ATK.BealReduction.coprime_bc_de_ab` (`BealReduction.lean:74`). É hipótese NOVA: não decorre de `DarmonMerel` positivo.
```lean
def DMDif (k : ℕ) : Prop := ∀ n A B C : ℕ, Odd n → 5 ≤ n → 0 < A → 0 < C → Nat.Coprime A B →
  A ^ n + C ^ k ≠ B ^ n
theorem sem_solucao_dif {k a b c x y z n : ℕ} (h : DMDif k) (hn : Odd n) (h5 : 5 ≤ n) (hx : k ∣ x)
    (hy : n ∣ y) (hz : n ∣ z) (ha : 0 < a) (hb : 0 < b) (hbc : Nat.Coprime b c) :
    a ^ x + b ^ y ≠ c ^ z := by
  obtain ⟨t, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hy; obtain ⟨s, rfl⟩ := hz
  intro e
  refine h n (b ^ r) (c ^ s) (a ^ t) hn h5 (pow_pos hb r) (pow_pos ha t) (hbc.pow r s) ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm r n, mul_comm t k, mul_comm s n, add_comm]
  exact e
```
O caso com `a`,`b` trocados sai por `add_comm`. Falta (mecânico): `ResidualFinal'` e o iff, usando k=2 e k=3.
Reduz: sob B2+B8+DMDif, 645.796 triplos saem do residual (cobertura 16,79% → ~25,11%). Incondicional: nada. B8 fica MAIS forte, não menor.

## Passo 2: família (2m,6k,6l), CONDICIONAL a um lema de Euler (reduz o residual só após o passo 3)
`A²+B⁶=C⁶` cai, pelas triplas pitagóricas, em `x³+y³=2z³` nos dois casos de paridade de B. Abaixo `EulerDoisCubos` é HIPÓTESE.
Depende de: `cubo`, `par_cubo` (`DarmonMerelSeis.lean`), `coprime_classification'`.
Prova da redução (sem sorry, não compilada): `/tmp/claude-0/-home-claude/5c7cb776-f152-516e-b7f0-66a381f3aa7e/scratchpad/agentes/Beal_passo2.lean`.
```lean
def EulerDoisCubos : Prop := ∀ x y z : ℤ, IsCoprime x y → x ^ 3 + y ^ 3 = 2 * z ^ 3 → z = 0 ∨ x = y
theorem sem_solucao_266 (hE : EulerDoisCubos) {a b c x y z : ℕ} (hx : 2 ∣ x) (hy : 6 ∣ y) (hz : 6 ∣ z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : Nat.Coprime a b) : a ^ x + b ^ y ≠ c ^ z
```
- B ímpar: `B³=M²−N²`, `M∓N=s³,t³`, logo `(s²)³+(t²)³=2C³`.
- B par: `{M,N}={4u³,v³}`, logo `C³+(−v²)³=2(2u²)³`.
Reduz (só depois do passo 3): 72.190 triplos incondicionais novos (11,43% → ~12,36%), com mdc = 2 como (4,6,6), dentro do domínio de O2; vale com `a`,`b` trocados.

## Passo 3: provar `EulerDoisCubos` (incondicional; é o que falta ao passo 2)
Fonte: Euler, Algebra II; Dickson, History II, cap. XXI; Mordell, Diophantine Equations, cap. 15 (conferir capítulo/página antes de citar).
Rota: `x=p+q`, `y=p−q` ⇒ `p(p²+3q²)=z³`; separar `3∣p`; descida em |z|. Lema-chave, molde (PID de 𝓞(ℚ(ζ₃)), `Mathlib.NumberTheory.NumberField.Cyclotomic.PID`):
```lean
-- molde, sem prova
-- ∀ p q s : ℤ, IsCoprime p q → Odd (p + q) → p ^ 2 + 3 * q ^ 2 = s ^ 3 →
--   ∃ a b : ℤ, p = a * (a ^ 2 - 9 * b ^ 2) ∧ q = 3 * b * (a ^ 2 - b ^ 2)
```
O `fermatLastTheoremThree` da Mathlib não se aplica direto (coeficiente 2 não é unidade). Estimativa não verificada: 150–250 linhas.
Não reduz B2 nem B8.

## Lema pequeno completo (exclusão mód 4; dispensa `Even c` de `mod8_expoentes_pares` em `BealFiltros.lean`)
```lean
theorem mod4_sem_solucao {a b c x y z : ℕ} (ha : Odd a) (hb : Odd b) (hx : Even x) (hy : Even y)
    (hz : 2 ≤ z) : a ^ x + b ^ y ≠ c ^ z := by
  intro h
  have h1 := ATK.BealFiltros.pow_par_mod_oito ha hx
  have h2 := ATK.BealFiltros.pow_par_mod_oito hb hy
  have hc : Even (c ^ z) := h ▸ (ha.pow).add_odd (hb.pow)
  have h3 := ATK.BealFiltros.quatro_dvd_pow (Nat.even_pow.mp hc).1 hz
  generalize a ^ x = A at *
  generalize b ^ y = B at *
  generalize c ^ z = C at *
  omega
```
É filtro: não retira triplo de expoentes do residual (só restringe bases).

## Ordem sugerida e B2
Passo 1 (horas), depois 3, depois 2. B2: o que falta são primos irregulares (23 em diante no kernel); não vi passo elementar terminável.
