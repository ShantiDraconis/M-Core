import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Hodge, objeto 1: `X(ℂ)` com a topologia clássica via `ℙᴺ(ℂ)`

Primeira das três construções que `ATK.HodgeOficial.ConstrucoesHodge` recebe como dado.

* `PN N = ℙᴺ(ℂ)`: a projetivização da Mathlib (`Projectivization ℂ ℂ^{N+1}`) com a **topologia
  quociente** de `ℂ^{N+1} ∖ {0}`. É a topologia clássica.
* `Zeros I`: o lugar dos zeros em `ℙᴺ(ℂ)` dos polinômios homogêneos de um ideal `I`. O teste de
  zero não depende do representante (`eval_smul_homog`, `mem_zeros_mk`).
* `XC I = X(ℂ)`: `Zeros I` com a topologia de subespaço, como objeto de `TopCat`.

Teoremas: `ℙᴺ(ℂ)` é compacto (`compactSpace_PN`, imagem da esfera unitária), `Zeros I` é fechado
(`isClosed_zeros`) e portanto `X(ℂ)` é compacto (`compactSpace_XC`).

Ponte com o esquema (obrigação, não assumida): para `V : VariedadeProjetivaLisa` com a imersão
fechada `X ⟶ ℙᴺ_ℂ` dada por um ideal homogêneo `I`, os pontos complexos de `X` ficam em bijeção
com `Zeros I`. Falta na Mathlib a correspondência entre imersões fechadas em `Proj` e ideais
homogêneos.
-/

open MvPolynomial Topology

namespace ATK.HodgeAnalitico

/-- `ℂ^{N+1}`. -/
abbrev V (N : ℕ) := Fin (N + 1) → ℂ

/-- `ℙᴺ(ℂ)`. -/
abbrev PN (N : ℕ) := Projectivization ℂ (V N)

/-- A topologia clássica de `ℙᴺ(ℂ)`: quociente de `ℂ^{N+1} ∖ {0}`. -/
instance (N : ℕ) : TopologicalSpace (PN N) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℂ (V N))))

theorem isQuotientMap_mk' (N : ℕ) :
    IsQuotientMap (Projectivization.mk' ℂ : {v : V N // v ≠ 0} → PN N) :=
  isQuotientMap_quot_mk

theorem continuous_mk' (N : ℕ) :
    Continuous (Projectivization.mk' ℂ : {v : V N // v ≠ 0} → PN N) :=
  (isQuotientMap_mk' N).continuous

/-! ## Polinômios homogêneos -/

/-- `f(c v) = cᵈ f(v)` para `f` homogêneo de grau `d`. -/
theorem eval_smul_homog {N : ℕ} {f : MvPolynomial (Fin (N + 1)) ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
    (c : ℂ) (v : V N) : eval (c • v) f = c ^ d * eval v f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have := hf (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdeg]
  ring

/-- O teste de zero não depende do representante. -/
theorem eval_smul_eq_zero_iff {N : ℕ} {f : MvPolynomial (Fin (N + 1)) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) {c : ℂ} (hc : c ≠ 0) (v : V N) :
    eval (c • v) f = 0 ↔ eval v f = 0 := by
  rw [eval_smul_homog hf, mul_eq_zero]
  simp [hc]

/-! ## O lugar dos zeros -/

/-- Zeros em `ℙᴺ(ℂ)` dos polinômios homogêneos de `I`. -/
def Zeros {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) : Set (PN N) :=
  {p | ∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval p.rep f = 0}

theorem mem_zeros_mk {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (v : V N) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ Zeros I ↔ ∀ f ∈ I, ∀ d, f.IsHomogeneous d → eval v f = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  simp only [Zeros, Set.mem_ofPred_eq, ← ha]
  refine forall₂_congr fun f _ => forall₂_congr fun d hf => ?_
  exact eval_smul_eq_zero_iff hf a.ne_zero v

/-- `Zeros I` é fechado na topologia clássica. -/
theorem isClosed_zeros {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) :
    IsClosed (Zeros I) := by
  rw [← (isQuotientMap_mk' N).isClosed_preimage]
  have : (Projectivization.mk' ℂ : {v : V N // v ≠ 0} → PN N) ⁻¹' Zeros I =
      ⋂ f ∈ I, ⋂ d ∈ {d | f.IsHomogeneous d}, {v : {v : V N // v ≠ 0} | eval v.1 f = 0} := by
    ext ⟨v, hv⟩
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_zeros_mk I v hv
  rw [this]
  refine isClosed_biInter fun f _ => isClosed_biInter fun d _ => ?_
  exact isClosed_eq ((MvPolynomial.continuous_eval f).comp continuous_subtype_val) continuous_const

/-! ## Compacidade -/

/-- `ℙᴺ(ℂ)` é compacto: imagem contínua da esfera unitária. -/
theorem compactSpace_PN (N : ℕ) : CompactSpace (PN N) := by
  have hS : IsCompact (Metric.sphere (0 : V N) 1) := isCompact_sphere 0 1
  have hne : ∀ v ∈ Metric.sphere (0 : V N) 1, v ≠ 0 := by
    intro v hv h
    simp [h] at hv
  let g : Metric.sphere (0 : V N) 1 → PN N := fun v => Projectivization.mk' ℂ ⟨v.1, hne v.1 v.2⟩
  have hg : Continuous g :=
    (continuous_mk' N).comp (continuous_subtype_val.subtype_mk _)
  have hsurj : Function.Surjective g := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      refine ⟨⟨(‖v‖⁻¹ : ℂ) • v, ?_⟩, ?_⟩
      · simp [norm_smul, hn]
      · show Projectivization.mk ℂ _ _ = Projectivization.mk ℂ v hv
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 (‖v‖⁻¹ : ℂ) (by simpa using hn), rfl⟩
  have : CompactSpace (Metric.sphere (0 : V N) 1) := isCompact_iff_compactSpace.mp hS
  exact ⟨by simpa [Set.image_univ, hsurj.range_eq] using isCompact_univ.image hg⟩


/-! ## Hausdorff -/

/-- Projeção ortogonal (normalizada) sobre a reta de `v`: `P(v)ᵢⱼ = vᵢ conj(vⱼ) / ‖v‖²`. -/
noncomputable def projV {N : ℕ} (v : V N) : Fin (N + 1) → Fin (N + 1) → ℂ :=
  fun i j => v i * star (v j) / ((‖v‖ : ℂ) ^ 2)

theorem projV_smul {N : ℕ} (v : V N) (hv : v ≠ 0) {t : ℂ} (ht : t ≠ 0) :
    projV (t • v) = projV v := by
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  have ht' : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ht
  have htt : t * star t = ((‖t‖ : ℂ)) ^ 2 := Complex.mul_conj' t
  funext i j
  simp only [projV, Pi.smul_apply, smul_eq_mul, norm_smul, star_mul']
  push_cast
  rw [div_eq_div_iff (pow_ne_zero _ (mul_ne_zero ht' hn)) (pow_ne_zero _ hn)]
  linear_combination (v i * star (v j) * (‖v‖ : ℂ) ^ 2) * htt

/-- A projeção como função em `ℙᴺ(ℂ)`. -/
noncomputable def proj {N : ℕ} : PN N → (Fin (N + 1) → Fin (N + 1) → ℂ) :=
  Projectivization.lift (fun v => projV v.1) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t rfl
    have ht : t ≠ 0 := by rintro rfl; simp at ha
    exact projV_smul b hb ht)

theorem continuous_proj (N : ℕ) : Continuous (proj (N := N)) := by
  rw [(isQuotientMap_mk' N).continuous_iff]
  have hc : Continuous (fun v : {v : V N // v ≠ 0} => projV v.1) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    refine Continuous.div ?_ ?_ ?_
    · exact ((continuous_apply i).comp continuous_subtype_val).mul
        ((continuous_star.comp (continuous_apply j)).comp continuous_subtype_val)
    · exact (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).pow 2
    · intro v
      exact pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr v.2)
  exact hc

theorem proj_injective (N : ℕ) : Function.Injective (proj (N := N)) := by
  intro p q h
  induction p using Projectivization.ind with
  | h v hv =>
  induction q using Projectivization.ind with
  | h w hw =>
  simp only [proj, Projectivization.lift_mk] at h
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra hc; push Not at hc; exact hw (funext hc)
  have hnv : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  have hnw : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  have hkk := congrFun (congrFun h k) k
  simp only [projV] at hkk
  have hwk : w k * star (w k) ≠ 0 := mul_ne_zero hk (star_ne_zero.mpr hk)
  have hvk : v k ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div, eq_comm, div_eq_zero_iff] at hkk
    rcases hkk with h1 | h1
    · exact hwk h1
    · exact pow_ne_zero _ hnw h1
  set c : ℂ := (star (w k) / (‖w‖ : ℂ) ^ 2) * ((‖v‖ : ℂ) ^ 2 / star (v k)) with hc
  have hc0 : c ≠ 0 := by
    simp only [hc]
    exact mul_ne_zero (div_ne_zero (star_ne_zero.mpr hk) (pow_ne_zero _ hnw))
      (div_ne_zero (pow_ne_zero _ hnv) (star_ne_zero.mpr hvk))
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 c hc0, ?_⟩
  funext i
  have hi := congrFun (congrFun h i) k
  simp only [projV] at hi
  have hsv : star (v k) ≠ 0 := star_ne_zero.mpr hvk
  show c * w i = v i
  calc c * w i = (w i * star (w k) / (‖w‖ : ℂ) ^ 2) * ((‖v‖ : ℂ) ^ 2 / star (v k)) := by
        rw [hc]; ring
    _ = (v i * star (v k) / (‖v‖ : ℂ) ^ 2) * ((‖v‖ : ℂ) ^ 2 / star (v k)) := by rw [hi]
    _ = v i := by field_simp

/-- `ℙᴺ(ℂ)` é Hausdorff: a projeção é contínua e injetiva num espaço de Hausdorff. -/
theorem t2Space_PN (N : ℕ) : T2Space (PN N) :=
  T2Space.of_injective_continuous (proj_injective N) (continuous_proj N)

/-! ## `X(ℂ)` -/

/-- `X(ℂ)` com a topologia clássica, para a variedade dada pelo ideal homogêneo `I`. -/
def XC {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) : TopCat.{0} := TopCat.of (Zeros I)

/-- `X(ℂ)` é compacto. -/
theorem compactSpace_XC {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) :
    CompactSpace (Zeros I) := by
  have := compactSpace_PN N
  exact isCompact_iff_compactSpace.mp (isClosed_zeros I).isCompact

end ATK.HodgeAnalitico

#print axioms ATK.HodgeAnalitico.eval_smul_homog
#print axioms ATK.HodgeAnalitico.mem_zeros_mk
#print axioms ATK.HodgeAnalitico.isClosed_zeros
#print axioms ATK.HodgeAnalitico.compactSpace_PN
#print axioms ATK.HodgeAnalitico.compactSpace_XC
#print axioms ATK.HodgeAnalitico.continuous_proj
#print axioms ATK.HodgeAnalitico.proj_injective
#print axioms ATK.HodgeAnalitico.t2Space_PN
