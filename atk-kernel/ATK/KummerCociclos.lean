import Mathlib

/-!
# Sequência de Kummer em cociclos explícitos (30/12/2026)

`G` age em `M` (`DistribMulAction`) e `n : ℕ`. Com `M[n] = {m | n • m = 0}` e `M^G` os pontos fixos,
a sequência de Kummer
`0 → M^G / n M^G → H¹(G, M[n]) → H¹(G, M)[n] → 0`
fica provada aqui no nível dos cociclos, sem tipos quociente:

* `kummerCoc_isCocycle`, `kummerCoc_torsion`: para `y` com `n • y ∈ M^G`, `g ↦ g • y − y` é um cociclo
  com valores em `M[n]`;
* `kummer_bemDefinida`: a classe não depende da raiz `y` escolhida;
* `kummer_nucleo`: a classe é nula em `H¹(G, M[n])` exatamente quando `n • y ∈ n M^G`;
* `kummer_imagem`: um cociclo com valores em `M[n]` é cobordo em `M` exatamente quando está na imagem;
* `kummer_sobre`: se `M` é `n`-divisível, toda classe de `H¹(G, M)` morta por `n` vem de `H¹(G, M[n])`.

Para uma curva elíptica `E/K` com `G = Gal(K̄/K)` e `M = E(K̄)` (que é `n`-divisível), isto é a
sequência de Kummer `0 → E(K)/nE(K) → H¹(K, E[n]) → H¹(K, E)[n] → 0`; a ação de Galois sobre os pontos
e a divisibilidade de `E(K̄)` não estão neste arquivo.
-/

namespace ATK.KummerCociclos

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Condição de cociclo `f (g h) = f g + g • f h`. -/
def IsCocycle (f : G → M) : Prop := ∀ g h, f (g * h) = f g + g • f h

/-- `f` é cobordo em `M`. -/
def IsCob (f : G → M) : Prop := ∃ m : M, ∀ g, f g = g • m - m

/-- `f` é cobordo de um elemento de `M[n]`. -/
def IsCobTors (n : ℕ) (f : G → M) : Prop := ∃ m : M, n • m = 0 ∧ ∀ g, f g = g • m - m

/-- Pontos fixos. -/
def Fixo (x : M) : Prop := ∀ g : G, g • x = x

/-- O cociclo de Kummer da raiz `y`. -/
def kummerCoc (y : M) : G → M := fun g => g • y - y

theorem smul_nsmul' (g : G) (n : ℕ) (m : M) : g • (n • m) = n • (g • m) :=
  smul_comm g n m

theorem kummerCoc_isCocycle (y : M) : IsCocycle (kummerCoc (G := G) y) := by
  intro g h
  simp only [kummerCoc, mul_smul, smul_sub]
  abel

theorem kummerCoc_torsion {n : ℕ} {y : M} (hy : Fixo (G := G) (n • y)) (g : G) :
    n • kummerCoc y g = 0 := by
  simp only [kummerCoc, nsmul_sub, ← smul_nsmul', hy g, sub_self]

/-- Duas raízes de `x` dão cociclos que diferem por um cobordo de `M[n]`. -/
theorem kummer_bemDefinida {n : ℕ} {y y' : M} (h : n • y = n • y') :
    IsCobTors (G := G) n (fun g => kummerCoc y g - kummerCoc y' g) :=
  ⟨y - y', by rw [nsmul_sub, h, sub_self], fun g => by simp only [kummerCoc, smul_sub]; abel⟩

/-- **Núcleo**: a classe de Kummer de `n • y` é nula em `H¹(G, M[n])` exatamente quando
`n • y ∈ n M^G`. -/
theorem kummer_nucleo {n : ℕ} (y : M) :
    IsCobTors (G := G) n (kummerCoc y) ↔ ∃ z : M, Fixo (G := G) z ∧ n • z = n • y := by
  constructor
  · rintro ⟨m, hm, hf⟩
    refine ⟨y - m, fun g => ?_, by rw [nsmul_sub, hm, sub_zero]⟩
    have := sub_eq_sub_iff_sub_eq_sub.mp (hf g)
    rw [smul_sub]
    exact this
  · rintro ⟨z, hz, hzy⟩
    refine ⟨y - z, by rw [nsmul_sub, hzy, sub_self], fun g => ?_⟩
    simp only [kummerCoc, smul_sub, hz g]
    abel

/-- **Imagem = núcleo**: um cociclo `f` com valores em `M[n]` é cobordo em `M` exatamente quando é,
a menos de um cobordo de `M[n]`, um cociclo de Kummer de uma raiz de um ponto fixo. -/
theorem kummer_imagem {n : ℕ} (f : G → M) (htor : ∀ g, n • f g = 0) :
    IsCob f ↔ ∃ y : M, Fixo (G := G) (n • y) ∧
      IsCobTors (G := G) n (fun g => f g - kummerCoc y g) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, fun g => ?_, ⟨0, by simp, fun g => by simp [kummerCoc, hm g]⟩⟩
    have h1 : g • m = m + f g := by rw [hm g]; abel
    rw [smul_nsmul', h1, nsmul_add, htor g, add_zero]
  · rintro ⟨y, -, m, -, hf⟩
    refine ⟨y + m, fun g => ?_⟩
    have := hf g
    simp only [kummerCoc] at this
    rw [smul_add]
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    abel

/-- **Sobrejetividade**: se `M` é `n`-divisível, todo cociclo `c` cuja classe é morta por `n` em
`H¹(G, M)` difere por um cobordo de um cociclo com valores em `M[n]`. -/
theorem kummer_sobre {n : ℕ} (hdiv : ∀ x : M, ∃ y, n • y = x) {c : G → M} (hc : IsCocycle c)
    (hn : IsCob (fun g => n • c g)) :
    ∃ w : M, IsCocycle (fun g => c g - kummerCoc w g) ∧ ∀ g, n • (c g - kummerCoc w g) = 0 := by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨w, rfl⟩ := hdiv m
  refine ⟨w, fun g h => ?_, fun g => ?_⟩
  · have h1 := hc g h
    have h2 := kummerCoc_isCocycle (G := G) w g h
    show c (g * h) - kummerCoc w (g * h) = (c g - kummerCoc w g) + g • (c h - kummerCoc w h)
    rw [h1, h2, smul_sub]
    abel
  · have := hm g
    simp only at this
    simp only [kummerCoc, nsmul_sub, ← smul_nsmul']
    rw [this]
    abel

/-- O lema de torção do pacote `terminal_chain` (outra frente), reaproveitado aqui:
duas raízes da mesma imagem diferem por um elemento de `M[n]`. -/
theorem lift_torsion (n : ℕ) (z b : M) (h : n • z = n • b) : n • (z - b) = 0 := by
  rw [nsmul_sub, h, sub_self]

end ATK.KummerCociclos

#print axioms ATK.KummerCociclos.kummerCoc_isCocycle
#print axioms ATK.KummerCociclos.kummerCoc_torsion
#print axioms ATK.KummerCociclos.kummer_bemDefinida
#print axioms ATK.KummerCociclos.kummer_nucleo
#print axioms ATK.KummerCociclos.kummer_imagem
#print axioms ATK.KummerCociclos.kummer_sobre
#print axioms ATK.KummerCociclos.lift_torsion
