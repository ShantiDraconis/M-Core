import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
open Set MeasureTheory
namespace SigmaAlgebras
structure SigmaAlgebra' (Ω : Type*) where
  measurableSets : Set (Set Ω)
  univ_mem : Set.univ ∈ measurableSets
  compl_mem : ∀ S ∈ measurableSets, Sᶜ ∈ measurableSets
  countable_union : ∀ f : ℕ → Set Ω, (∀ n, f n ∈ measurableSets) →
    (⋃ n, f n) ∈ measurableSets


structure DynkinSystem (Ω : Type*) where
  sets : Set (Set Ω)
  univ_mem : Set.univ ∈ sets
  compl_mem : ∀ A B, A ∈ sets → B ∈ sets → A ⊆ B → B \ A ∈ sets
  countable_union_disjoint : ∀ f : ℕ → Set Ω, (∀ n, f n ∈ sets) →
    Pairwise (fun i j => Disjoint (f i) (f j)) → (⋃ n, f n) ∈ sets


variable {Ω : Type*}
theorem union_mem (Sg : SigmaAlgebra' Ω) {A B : Set Ω}
    (hA : A ∈ Sg.measurableSets) (hB : B ∈ Sg.measurableSets) :
    A ∪ B ∈ Sg.measurableSets := by
  let f : ℕ → Set Ω := fun n => if n = 0 then A else B
  have hf : ∀ n, f n ∈ Sg.measurableSets := by
    intro n
    by_cases h : n = 0 <;> simp [f, h, hA, hB]
  have heq : (⋃ n, f n) = A ∪ B := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h : n = 0
      · exact Or.inl (by simpa [f,h] using hn)
      · exact Or.inr (by simpa [f,h] using hn)
    · rintro (ha|hb)
      · exact ⟨0, by simpa [f] using ha⟩
      · exact ⟨1, by simpa [f] using hb⟩
  rw [← heq]
  exact Sg.countable_union f hf

theorem inter_mem (Sg : SigmaAlgebra' Ω) {A B : Set Ω}
    (hA : A ∈ Sg.measurableSets) (hB : B ∈ Sg.measurableSets) :
    A ∩ B ∈ Sg.measurableSets := by
  have h := Sg.compl_mem _ (union_mem Sg (Sg.compl_mem A hA) (Sg.compl_mem B hB))
  simpa using h

-- Original declared 'theorem' for a Type-valued constructor; use def.
def sigma_is_dynkin (Sg : SigmaAlgebra' Ω) : DynkinSystem Ω where
  sets := Sg.measurableSets
  univ_mem := Sg.univ_mem
  compl_mem := fun A B hA hB _ => by
    have h := inter_mem Sg hB (Sg.compl_mem A hA)
    simpa only [Set.sdiff_eq] using h
  countable_union_disjoint := fun f hf _ => Sg.countable_union f hf

theorem original_sets (Sg : SigmaAlgebra' Ω) :
    (sigma_is_dynkin Sg).sets = Sg.measurableSets := rfl

-- A family containing the point true is closed under nonempty countable unions
-- and intersections, but not complements. This refutes the purported
-- monotone-class assertion for an arbitrary intersection-closed generator.
def M : Set (Set Bool) := {S | true ∈ S}
def G : Set (Set Bool) := {{true}}
def generatedSigmaAlgebra (Ω : Type*) (𝒢 : Set (Set Ω)) : SigmaAlgebra' Ω where
  measurableSets := { S | ∀ Sg : SigmaAlgebra' Ω, 𝒢 ⊆ Sg.measurableSets → S ∈ Sg.measurableSets }
  univ_mem := fun Sg _ => Sg.univ_mem
  compl_mem := fun S hS Sg hG => Sg.compl_mem S (hS Sg hG)
  countable_union := fun f hf Sg hG => Sg.countable_union f (fun n => hf n Sg hG)

theorem generator_subset (Ω : Type*) (𝒢 : Set (Set Ω)) :
    𝒢 ⊆ (generatedSigmaAlgebra Ω 𝒢).measurableSets := by
  intro S hS Sg hG
  exact hG hS

theorem generated_smallest (Ω : Type*) (𝒢 : Set (Set Ω)) (Sg : SigmaAlgebra' Ω)
    (h : 𝒢 ⊆ Sg.measurableSets) :
    (generatedSigmaAlgebra Ω 𝒢).measurableSets ⊆ Sg.measurableSets := by
  intro S hS
  exact hS Sg h

theorem mono_counterexample :
    (∀ A B, A ∈ G → B ∈ G → A ∩ B ∈ G) ∧
    (Set.univ ∈ M) ∧
    (∀ f : ℕ → Set Bool, (∀ n, f n ∈ M) → Monotone f → (⋃ n, f n) ∈ M) ∧
    (∀ f : ℕ → Set Bool, (∀ n, f n ∈ M) → Antitone f → (⋂ n, f n) ∈ M) ∧
    G ⊆ M ∧ ¬ (generatedSigmaAlgebra Bool G).measurableSets ⊆ M := by
  refine ⟨?_, by simp [M], ?_, ?_, ?_, ?_⟩
  · intro A B hA hB
    simp [G] at hA hB
    subst A; subst B
    simp [G]
  · intro f hf _
    exact Set.mem_iUnion.mpr ⟨0, hf 0⟩
  · intro f hf _
    exact Set.mem_iInter.mpr hf
  · intro A hA
    simp [G] at hA
    subst A
    simp [M]
  · intro h
    have hg : ({true} : Set Bool) ∈ G := by simp [G]
    have hn : ({true} : Set Bool)ᶜ ∈ (generatedSigmaAlgebra Bool G).measurableSets := by
      change ∀ Sg : SigmaAlgebra' Bool, G ⊆ Sg.measurableSets → ({true} : Set Bool)ᶜ ∈ Sg.measurableSets
      intro Sg hSg
      exact Sg.compl_mem _ (hSg hg)
    have hm := h hn
    simp [M] at hm

#print axioms union_mem
#print axioms inter_mem
#print axioms sigma_is_dynkin
#print axioms original_sets
#print axioms generatedSigmaAlgebra
#print axioms generator_subset
#print axioms generated_smallest
#print axioms mono_counterexample
end SigmaAlgebras

namespace Classical.Algebra.Groups
variable {G : Type*} [Group G]
theorem subgroup_has_one (H : Subgroup G) : (1 : G) ∈ H := H.one_mem
#print axioms subgroup_has_one
end Classical.Algebra.Groups

namespace ATK.MundoHipotetico
inductive Conectivo
  | e | ou | implica | equivale
  deriving DecidableEq, Repr

/-- Fórmulas sobre átomos de tipo `α`. -/
inductive Formula (α : Type*)
  | atomo : α → Formula α
  | nao : Formula α → Formula α
  | bin : Conectivo → Formula α → Formula α → Formula α

/-- Interpretação de um conectivo. -/
def Conectivo.interp : Conectivo → Prop → Prop → Prop
  | .e, p, q => p ∧ q
  | .ou, p, q => p ∨ q
  | .implica, p, q => p → q
  | .equivale, p, q => p ↔ q

/-- Semântica: cada átomo recebe uma proposição. -/
def Formula.avaliar {α : Type*} (v : α → Prop) : Formula α → Prop
  | .atomo a => v a
  | .nao φ => ¬ φ.avaliar v
  | .bin c φ ψ => c.interp (φ.avaliar v) (ψ.avaliar v)

section Leis

variable {α : Type*} (v : α → Prop) (φ ψ χ : Formula α)

theorem modus_ponens (h : (Formula.bin .implica φ ψ).avaliar v) (hφ : φ.avaliar v) :
    ψ.avaliar v := h hφ


end Leis
#print axioms modus_ponens
end ATK.MundoHipotetico

