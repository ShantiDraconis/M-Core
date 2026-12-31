import ATK.KummerCociclos
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Kummer para curvas de Weierstrass: ação de Galois nos pontos (30/12/2026)

Para `W : WeierstrassCurve K` e uma extensão `L/K`, o grupo `L ≃ₐ[K] L` age nos pontos
`W(L)` por `Point.map` (aditiva, com `map_map`). Com essa ação, a sequência de Kummer de
`ATK.KummerCociclos` vale para `M = W(L)`:

* cociclos de Kummer com valores em `W(L)[n]`, bem definidos, com núcleo `n · W(L)^G`;
* imagem = núcleo do mapa para `H¹(G, W(L))`;
* sobrejetividade sobre `H¹(G, W(L))[n]` quando `W(L)` é `n`-divisível (hipótese explícita;
  vale para `L` algebricamente fechado, mas a divisibilidade não está provada aqui).
-/

namespace ATK.KummerEliptica

open WeierstrassCurve WeierstrassCurve.Affine

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Algebra K L] (W : WeierstrassCurve K)

/-- `σ • P = Point.map σ P`. -/
noncomputable instance galoisAcao : DistribMulAction (L ≃ₐ[K] L) (W⁄L).Point where
  smul σ P := Point.map (W' := W) (σ : L →ₐ[K] L) P
  one_smul P := by
    show Point.map (W' := W) ((1 : L ≃ₐ[K] L) : L →ₐ[K] L) P = P
    cases P <;> rfl
  mul_smul σ τ P := by
    show Point.map (W' := W) ((σ * τ : L ≃ₐ[K] L) : L →ₐ[K] L) P =
      Point.map (W' := W) (σ : L →ₐ[K] L) (Point.map (W' := W) (τ : L →ₐ[K] L) P)
    rw [Point.map_map]
    rfl
  smul_zero σ := Point.map_zero _
  smul_add σ P Q := map_add _ P Q

theorem smul_def (σ : L ≃ₐ[K] L) (P : (W⁄L).Point) :
    σ • P = Point.map (W' := W) (σ : L →ₐ[K] L) P := rfl

open ATK.KummerCociclos

/-- Núcleo da aplicação de Kummer para os pontos de `W` sobre `L`. -/
theorem kummer_nucleo_eliptica (n : ℕ) (Y : (W⁄L).Point) :
    IsCobTors (G := L ≃ₐ[K] L) n (kummerCoc Y) ↔
      ∃ Z : (W⁄L).Point, Fixo (G := L ≃ₐ[K] L) Z ∧ n • Z = n • Y :=
  kummer_nucleo Y

/-- Imagem = núcleo para os pontos de `W` sobre `L`. -/
theorem kummer_imagem_eliptica (n : ℕ) (f : (L ≃ₐ[K] L) → (W⁄L).Point)
    (htor : ∀ g, n • f g = 0) :
    IsCob f ↔ ∃ Y : (W⁄L).Point, Fixo (G := L ≃ₐ[K] L) (n • Y) ∧
      IsCobTors (G := L ≃ₐ[K] L) n (fun g => f g - kummerCoc Y g) :=
  kummer_imagem f htor

/-- Sobrejetividade sobre `H¹(G, W(L))[n]`, sob a divisibilidade de `W(L)` por `n`. -/
theorem kummer_sobre_eliptica (n : ℕ) (hdiv : ∀ P : (W⁄L).Point, ∃ Q, n • Q = P)
    {c : (L ≃ₐ[K] L) → (W⁄L).Point} (hc : IsCocycle c) (hn : IsCob (fun g => n • c g)) :
    ∃ Q : (W⁄L).Point, IsCocycle (fun g => c g - kummerCoc Q g) ∧
      ∀ g, n • (c g - kummerCoc Q g) = 0 :=
  kummer_sobre hdiv hc hn

/-- Pontos de `W(K)` vistos em `W(L)` são fixos pela ação de Galois. -/
theorem fixo_baseChange (Q : (W⁄K).Point) :
    Fixo (G := L ≃ₐ[K] L) (Point.map (W' := W) (Algebra.ofId K L) Q) := by
  intro σ
  rw [smul_def, Point.map_map,
    show (σ : L →ₐ[K] L).comp (Algebra.ofId K L) = Algebra.ofId K L from Subsingleton.elim _ _]

/-- **Pontos fixos = pontos racionais**: para `L/K` de Galois finita, os pontos de `W(L)` fixos por
`Gal(L/K)` são exatamente os de `W(K)`. -/
theorem fixo_iff_racional [FiniteDimensional K L] [IsGalois K L] (P : (W⁄L).Point) :
    Fixo (G := L ≃ₐ[K] L) P ↔ ∃ Q : (W⁄K).Point, Point.map (W' := W) (Algebra.ofId K L) Q = P := by
  constructor
  · intro hP
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, rfl⟩
    · have hxy : ∀ σ : L ≃ₐ[K] L, σ x = x ∧ σ y = y := by
        intro σ
        have := hP σ
        rw [smul_def, Point.map_some] at this
        simpa using this
      obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr
        (fun σ => (hxy σ).1)
      obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) y).mpr
        (fun σ => (hxy σ).2)
      have h' : (W⁄L).Nonsingular ((Algebra.ofId K L) a) ((Algebra.ofId K L) b) := by
        simpa [ha, hb] using h
      have h0 : (W⁄K).Nonsingular a b :=
        (Affine.baseChange_nonsingular (W := W) (Algebra.ofId K L).injective a b).mp h'
      refine ⟨Point.some _ _ h0, ?_⟩
      rw [Point.map_some]
      simp [ha, hb]
  · rintro ⟨Q, rfl⟩
    exact fixo_baseChange W Q

/-- **Injeção de Kummer racional**: para `L/K` de Galois finita, `P ∈ W(K)` e uma raiz `Y ∈ W(L)` de
`n • Y = P`, a classe de Kummer de `P` em `H¹(Gal(L/K), W(L)[n])` é nula exatamente quando
`P ∈ n · W(K)`. Logo `W(K)/n W(K)` injeta em `H¹(Gal(L/K), W(L)[n])`. -/
theorem kummer_nucleo_racional [FiniteDimensional K L] [IsGalois K L] (n : ℕ) (P : (W⁄K).Point)
    (Y : (W⁄L).Point) (hY : n • Y = Point.map (W' := W) (Algebra.ofId K L) P) :
    IsCobTors (G := L ≃ₐ[K] L) n (kummerCoc Y) ↔ ∃ Q : (W⁄K).Point, n • Q = P := by
  rw [kummer_nucleo]
  constructor
  · rintro ⟨Z, hZ, hnZ⟩
    obtain ⟨Q, rfl⟩ := (fixo_iff_racional W Z).mp hZ
    refine ⟨Q, Point.map_injective (W' := W) (Algebra.ofId K L) ?_⟩
    rw [map_nsmul, hnZ, hY]
  · rintro ⟨Q, rfl⟩
    exact ⟨_, fixo_baseChange W Q, by rw [← map_nsmul, hY]⟩

end ATK.KummerEliptica

#print axioms ATK.KummerEliptica.galoisAcao
#print axioms ATK.KummerEliptica.kummer_nucleo_eliptica
#print axioms ATK.KummerEliptica.kummer_imagem_eliptica
#print axioms ATK.KummerEliptica.kummer_sobre_eliptica
#print axioms ATK.KummerEliptica.fixo_iff_racional
#print axioms ATK.KummerEliptica.kummer_nucleo_racional
