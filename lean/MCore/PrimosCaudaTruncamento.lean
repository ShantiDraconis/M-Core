/-!
# O teorema proposto: "o mesmo padrão em outro limite"

Formalização em Lean 4 (somente o núcleo do Lean, sem Mathlib, sem lacunas de prova, sem
axiomas novos) da proposta:

> "É o mesmo padrão, só que em outro limite; por isso os 8 problemas devem ser analisados
> juntos, com base nos primos, na cauda e no truncamento."

somada às versões anteriores da mesma ideia ("o problema é o axioma invertido,
Riemann = −Riemann" e "a mesma simetria ½ está em todos os problemas").

A proposta junta afirmações de natureza lógica diferente. Cada uma vira aqui um enunciado
preciso, com o status que o kernel do Lean consegue sustentar:

| Parte | Enunciado | Status |
|-------|-----------|--------|
| P1 | Forma literal: padrão visto em todos os limites testados ⇒ vale em todo limite, em todos os problemas | REFUTADA (`propostaLiteral_falsa`) |
| P2 | "Valer em todos os limites" é exatamente o problema inteiro | PROVADA (`todos_os_limites_iff`) |
| P3 | Nenhuma quantidade finita de limites basta | PROVADA (`nenhum_limite_finito_basta`, `euler41_quebra`) |
| P4 | Ter o mesmo padrão não transfere a verdade de um problema para outro | PROVADA (`esquema_nao_transfere`) |
| P5 | Simetria s ↦ 1 − s sozinha não põe zeros na reta ½ | PROVADA (`simetria_nao_basta`) |
| P6 | "Riemann = −Riemann" (P ↔ ¬P) | REFUTADA (`sem_autonegacao`) |
| P7 | O ½ local em cada primo (Hasse: (p + 1 − N_p)² ≤ 4p) | INSTÂNCIAS VERIFICADAS: 4 curvas, todo primo ímpar p < 500 |
| P8 | RH ⇔ a cauda dos primos fica abaixo de 6·n^(3/2) em todo limite n | ENUNCIADO (`RH_cauda`), ABERTO; casos n ≤ 6 verificados |

Auditoria: `audit/kernel/PrimosCaudaTruncamentoAudit.lean` (CI:
`.github/workflows/primos-cauda-truncamento.yml`). Texto legível e companheiro numérico:
`PUBLICATION/PAPERS/primos_cauda_truncamento/`.

O que fica em aberto é exatamente `RH_cauda` (P8), que equivale à Hipótese de Riemann
pelo teorema de Davis–Matiyasevich–Robinson (1976). Essa equivalência é citada, não
formalizada aqui. Nada neste arquivo afirma `RH_cauda`, nem qualquer outro problema do
milênio.
-/

namespace MCore.PrimosCaudaTruncamento

/-! ## §0 Aritmética de primos sem Mathlib -/

/-- `true` se nenhum `d` com `d₀ ≤ d` e `d² ≤ n` divide `n` (busca com combustível). -/
def semDivisorDesde (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true
    else if n % d = 0 then false
    else semDivisorDesde n fuel (d + 1)

/-- Teste de primalidade por divisão até √n. -/
def isPrime (n : Nat) : Bool := decide (2 ≤ n) && semDivisorDesde n n 2

/-! ## §1 (P1, P3) Um padrão real, visto em 40 limites, que quebra no 41º

O polinômio de Euler n² + n + 41 dá primo para n = 0, 1, …, 39 e falha em n = 40,
porque 40² + 40 + 41 = 41². -/

def euler41 (n : Nat) : Prop := isPrime (n * n + n + 41) = true

instance : DecidablePred euler41 := fun n =>
  inferInstanceAs (Decidable (isPrime (n * n + n + 41) = true))

/-- O padrão vale em todos os limites n ≤ 39 (verificado pelo kernel). -/
theorem euler41_ate_39 : ∀ n, n ≤ 39 → euler41 n := by decide

/-- …e quebra em n = 40. -/
theorem euler41_quebra : ¬ euler41 40 := by decide

/-- **Forma literal da proposta.** `Q k n` é o problema `k` (k = 0, …, 7) truncado no
limite `n`. A proposta diz: se o padrão vale em todos os limites `n ≤ N` de um problema,
então vale em todo limite e em todos os problemas. -/
def PropostaLiteral : Prop :=
  ∀ (Q : Nat → Nat → Prop) (N : Nat), (∀ n, n ≤ N → Q 0 n) → ∀ k n, Q k n

/-- **P1 — refutada.** Basta o padrão de Euler: vale nos limites 0…39 e falha em 40. -/
theorem propostaLiteral_falsa : ¬ PropostaLiteral := fun h =>
  euler41_quebra (h (fun _ n => euler41 n) 39 euler41_ate_39 0 40)

/-- **P2 — provada.** Valer "em todos os limites" é o mesmo que o problema inteiro:
truncar não reduz nada, só reescreve. -/
theorem todos_os_limites_iff (Q : Nat → Prop) :
    (∀ N, ∀ n, n ≤ N → Q n) ↔ ∀ n, Q n :=
  ⟨fun h n => h n n (Nat.le_refl n), fun h _ n _ => h n⟩

/-- **P3 — provada.** Para qualquer limite `N`, há um padrão que vale até `N` e é falso. -/
theorem nenhum_limite_finito_basta (N : Nat) :
    ∃ Q : Nat → Prop, (∀ n, n ≤ N → Q n) ∧ ¬ ∀ n, Q n :=
  ⟨fun n => n ≤ N, fun _ h => h, fun h => by have := h (N + 1); omega⟩

/-! ## §2 (P4) O mesmo padrão não transfere a verdade entre problemas -/

/-- **P4 — provada.** Dois "problemas" sobre os mesmos números (n² + n + 41) coincidem
em todos os limites 0…39; um é verdadeiro em todo limite e o outro é falso. Ter o mesmo
padrão nos limites observados não decide nem o próprio problema, nem o vizinho. -/
theorem esquema_nao_transfere :
    ∃ Q₁ Q₂ : Nat → Prop,
      (∀ n, n ≤ 39 → (Q₁ n ↔ Q₂ n)) ∧ (∀ n, Q₁ n) ∧ ¬ ∀ n, Q₂ n :=
  ⟨fun n => 41 ≤ n * n + n + 41, euler41,
   fun n hn => ⟨fun _ => euler41_ate_39 n hn, fun _ => Nat.le_add_left _ _⟩,
   fun _ => Nat.le_add_left _ _,
   fun h => euler41_quebra (h 40)⟩

/-! ## §3 (P5) A simetria ½ sozinha não localiza os zeros

Modelo inteiro: `t = 10·s`, então a simetria s ↦ 1 − s vira t ↦ 10 − t e a reta
crítica s = ½ vira t = 5. O polinômio f(t) = (t − 3)(t − 7) tem a simetria e zeros em
t = 3 e t = 7 (s = 0,3 e s = 0,7), fora da reta. Na análise, o exemplo real é a função
de Davenport–Heilbronn: tem a mesma equação funcional que ζ e zeros fora de ½ (um deles
calculado antes: 0,8085 + 85,6993 i); ela não tem produto de Euler. -/

def fSim (t : Int) : Int := (t - 3) * (t - 7)

theorem fSim_simetrica (t : Int) : fSim (10 - t) = fSim t := by
  unfold fSim
  have h1 : 10 - t - 3 = -(t - 7) := by omega
  have h2 : 10 - t - 7 = -(t - 3) := by omega
  rw [h1, h2, Int.neg_mul_neg, Int.mul_comm]

/-- **P5 — provada.** Existe uma função com a simetria s ↦ 1 − s e um zero fora de ½. -/
theorem simetria_nao_basta :
    ∃ f : Int → Int, (∀ t, f (10 - t) = f t) ∧ ∃ t, f t = 0 ∧ t ≠ 5 :=
  ⟨fSim, fSim_simetrica, 3, by decide, by decide⟩

/-! ## §4 (P6) "Riemann = −Riemann" -/

/-- **P6 — refutada.** Nenhuma proposição é equivalente à própria negação; um enunciado
não "fecha" ao coincidir com o seu inverso. -/
theorem sem_autonegacao (P : Prop) : ¬ (P ↔ ¬ P) := fun h =>
  have hn : ¬ P := fun hp => h.mp hp hp
  hn (h.mpr hn)

/-! ## §5 (P7) O ½ local em cada primo: Hasse para curvas elípticas

Para a curva y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆ e um primo ímpar p, N_p conta os
pontos sobre 𝔽_p (com o ponto no infinito). Hasse (1933): |p + 1 − N_p| ≤ 2·p^(1/2).
É a "Hipótese de Riemann" da curva sobre 𝔽_p, provada para todo p (Weil e Deligne a
estendem a variedades). Aqui o kernel confere as instâncias p < 500; a prova geral não
está formalizada. Os N_p são também os fatores do produto truncado ∏_{p≤X} N_p/p da BSD.

A contagem completa o quadrado: (2y + a₁x + a₃)² = 4(x³ + a₂x² + a₄x + a₆) + (a₁x + a₃)²,
e o número de raízes de v² = r em 𝔽_p vem do critério de Euler. -/

structure Curva where
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a6 : Int

/-- Representante em `0 … p−1` de um coeficiente inteiro. -/
def modN (c : Int) (p : Nat) : Nat := (c % (p : Int)).toNat

/-- Lado direito depois de completar o quadrado, módulo p. -/
def ladoDireito (E : Curva) (p x : Nat) : Nat :=
  let A1 := modN E.a1 p
  let A2 := modN E.a2 p
  let A3 := modN E.a3 p
  let A4 := modN E.a4 p
  let A6 := modN E.a6 p
  (4 * (x * x * x + A2 * x * x + A4 * x + A6) + (A1 * x + A3) * (A1 * x + A3)) % p

/-- Número de v ∈ 𝔽_p com v² = r (p primo ímpar), pelo critério de Euler. -/
def raizes (r p : Nat) : Nat :=
  if r % p = 0 then 1 else if r ^ ((p - 1) / 2) % p = 1 then 2 else 0

def somaRaizes (E : Curva) (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => raizes (ladoDireito E p k) p + somaRaizes E p k

/-- N_p: pontos da curva sobre 𝔽_p, incluindo o ponto no infinito. -/
def pontos (E : Curva) (p : Nat) : Nat := 1 + somaRaizes E p p

/-- (p + 1 − N_p)² ≤ 4p, isto é, |a_p| ≤ 2·√p. -/
def hasseOK (E : Curva) (p : Nat) : Bool :=
  let N := pontos E p
  let d := if p + 1 ≤ N then N - (p + 1) else (p + 1) - N
  decide (d * d ≤ 4 * p)

def primosImparesAte (B : Nat) : List Nat :=
  (List.range B).filter (fun p => decide (3 ≤ p) && isPrime p)

def hasseAte (E : Curva) (B : Nat) : Bool := (primosImparesAte B).all (hasseOK E)

/-- As curvas de `PUBLICATION/PAPERS/primos_cauda_truncamento/primes_truncation.py`, de postos
0, 1, 2 e 3. -/
def c32a2 : Curva := ⟨0, 0, 0, -1, 0⟩
def c37a1 : Curva := ⟨0, 0, 1, -1, 0⟩
def c389a1 : Curva := ⟨0, 1, 1, -2, 0⟩
def c5077a1 : Curva := ⟨0, 0, 1, -7, 6⟩

/-- Sanidade da contagem: N_3 = 7 para 37a1 (a_3 = −3) e N_5 = 8 para 37a1 (a_5 = −2). -/
theorem pontos_37a1_pequenos : pontos c37a1 3 = 7 ∧ pontos c37a1 5 = 8 := by decide

theorem hasse_32a2 : hasseAte c32a2 500 = true := by decide +kernel
theorem hasse_37a1 : hasseAte c37a1 500 = true := by decide +kernel
theorem hasse_389a1 : hasseAte c389a1 500 = true := by decide +kernel
theorem hasse_5077a1 : hasseAte c5077a1 500 = true := by decide +kernel

/-! ## §6 (P8) A forma exata da proposta para Riemann: primos, truncamento e cauda

Davis, Matiyasevich e Robinson (1976): a Hipótese de Riemann é equivalente a

  (∑_{k ≤ δ(n)} 1/k − n²/2)² < 36·n³   para todo n = 1, 2, 3, …

onde δ(x) = ∏_{m < x} ∏_{j ≤ m} η(j), com η(p^k) = p para p primo e k ≥ 1, e
η(j) = 1 nos demais casos.

Leitura na linguagem da proposta:
* **primos**: ∏_{j ≤ m} η(j) = mmc(1, …, m) = e^{ψ(m)}, a soma de Chebyshev truncada em m;
* **truncamento**: δ(n) = ∏_{m<n} e^{ψ(m)}, e a soma harmônica até δ(n) ≈ ∑_{m<n} ψ(m);
* **cauda**: o desvio em relação a n²/2 tem de ficar abaixo de 6·n^(3/2) = 6·n·n^(1/2);
  o ½ é o expoente da cauda;
* **todo limite**: a desigualdade tem de valer para todo n, não para os n testados (P3).

Em inteiros: com H = A/L (L = mmc(1, …, δ(n)), A = ∑_{k ≤ δ(n)} L/k), a desigualdade
equivale a (2A − n²L)² < 144·n³·L². -/

/-- Menor divisor `d ≥ d₀` de `n` com `d² ≤ n`; devolve `n` se não houver. -/
def menorFatorDesde (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | fuel + 1, d =>
    if n < d * d then n
    else if n % d = 0 then d
    else menorFatorDesde n fuel (d + 1)

/-- Divide `m` por `p` enquanto der. -/
def tiraFator (p : Nat) : Nat → Nat → Nat
  | 0, m => m
  | fuel + 1, m => if 2 ≤ p ∧ 0 < m ∧ m % p = 0 then tiraFator p fuel (m / p) else m

/-- η(j) = p se j = p^k (p primo, k ≥ 1); 1 caso contrário. -/
def eta (j : Nat) : Nat :=
  if j < 2 then 1 else
    let p := menorFatorDesde j j 2
    if tiraFator p j j = 1 then p else 1

/-- ∏_{1 ≤ j ≤ m} η(j). -/
def prodEta : Nat → Nat
  | 0 => 1
  | m + 1 => eta (m + 1) * prodEta m

/-- δ(x) = ∏_{m < x} ∏_{j ≤ m} η(j). -/
def delta : Nat → Nat
  | 0 => 1
  | x + 1 => prodEta x * delta x

/-- mmc(1, …, D). -/
def mmcAte : Nat → Nat
  | 0 => 1
  | D + 1 => Nat.lcm (D + 1) (mmcAte D)

/-- ∑_{k=1}^{D} L/k (numerador de H_D sobre o denominador comum L). -/
def numHarm (L : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => L / (k + 1) + numHarm L k

/-- A desigualdade de Davis–Matiyasevich–Robinson no limite `n`, em aritmética inteira. -/
def caudaDMRb (n : Nat) : Bool :=
  let D := delta n
  let L := mmcAte D
  let A := numHarm L D
  let u := 2 * A
  let v := n * n * L
  let d := if v ≤ u then u - v else v - u
  decide (d * d < 144 * n ^ 3 * L * L)

def caudaDMR (n : Nat) : Prop := caudaDMRb n = true

instance : DecidablePred caudaDMR := fun n =>
  inferInstanceAs (Decidable (caudaDMRb n = true))

/-- **P8 — enunciado, em aberto.** A cauda dos primos respeita o tamanho n^(3/2) em todo
limite n. Pelo teorema de Davis–Matiyasevich–Robinson (1976), isto equivale à Hipótese
de Riemann. Este arquivo só define o enunciado; não o afirma. -/
def RH_cauda : Prop := ∀ n, 1 ≤ n → caudaDMR n

/-- Sanidade de δ: δ(1..6) = 1, 1, 2, 12, 144, 8640. -/
theorem delta_valores :
    delta 1 = 1 ∧ delta 2 = 1 ∧ delta 3 = 2 ∧ delta 4 = 12 ∧ delta 5 = 144 ∧
      delta 6 = 8640 := by decide

/-- Os seis primeiros limites (δ(6) = 8640 termos da soma harmônica, valor exato). Pelo P3,
isto não prova `RH_cauda`, nem chega perto. -/
theorem caudaDMR_ate_6 : ∀ n, n ≤ 6 → 1 ≤ n → caudaDMR n := by decide +kernel

/-! ## §7 O teorema, formalizado

Tudo o que a análise sustenta, num só enunciado verificado pelo kernel. `RH_cauda` não
aparece como hipótese nem como conclusão: continua aberto. -/

theorem teorema_proposto_formalizado :
    -- P1: a forma literal da proposta é falsa
    ¬ PropostaLiteral ∧
    -- P2: "em todos os limites" é o próprio problema
    (∀ Q : Nat → Prop, (∀ N, ∀ n, n ≤ N → Q n) ↔ ∀ n, Q n) ∧
    -- P3: nenhum limite finito basta
    (∀ N, ∃ Q : Nat → Prop, (∀ n, n ≤ N → Q n) ∧ ¬ ∀ n, Q n) ∧
    -- P4: o mesmo padrão não transfere verdade
    (∃ Q₁ Q₂ : Nat → Prop, (∀ n, n ≤ 39 → (Q₁ n ↔ Q₂ n)) ∧ (∀ n, Q₁ n) ∧ ¬ ∀ n, Q₂ n) ∧
    -- P5: a simetria sozinha não põe os zeros em ½
    (∃ f : Int → Int, (∀ t, f (10 - t) = f t) ∧ ∃ t, f t = 0 ∧ t ≠ 5) ∧
    -- P6: nenhum enunciado é o seu próprio inverso
    (∀ P : Prop, ¬ (P ↔ ¬ P)) ∧
    -- P7: o ½ local (Hasse) nas quatro curvas, todo primo ímpar p < 500
    (hasseAte c32a2 500 = true ∧ hasseAte c37a1 500 = true ∧
      hasseAte c389a1 500 = true ∧ hasseAte c5077a1 500 = true) ∧
    -- P8: a cauda de Riemann nos seis primeiros limites (o enunciado geral fica aberto)
    (∀ n, n ≤ 6 → 1 ≤ n → caudaDMR n) :=
  ⟨propostaLiteral_falsa, todos_os_limites_iff, nenhum_limite_finito_basta,
   esquema_nao_transfere, simetria_nao_basta, sem_autonegacao,
   ⟨hasse_32a2, hasse_37a1, hasse_389a1, hasse_5077a1⟩, caudaDMR_ate_6⟩

end MCore.PrimosCaudaTruncamento
