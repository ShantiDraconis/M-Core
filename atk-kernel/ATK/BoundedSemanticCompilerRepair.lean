import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Equiv.List

/-!
Repair of the unbounded semantic compiler route: bounded evaluation has
primitive-recursive semantics and converges pointwise to the historical
totalized selfInput. This is not a uniform time bound or a proof of P≠NP.
-/
namespace ATK.BoundedSemanticCompilerRepair
open Nat.Partrec
abbrev BitString := List Bool
def encodeBitsNat (x : BitString) : Nat := Encodable.encode x
def decodeBitsNat (n : Nat) : Option BitString := Encodable.decode n
def decodeBitsNatD (n : Nat) : BitString := (decodeBitsNat n).getD []

noncomputable def selfInput (c : Code) : BitString := by
  classical
  exact if h : (c.eval 0).Dom then decodeBitsNatD ((c.eval 0).get h) else []

def boundedInput (k : ℕ) (c : Code) : BitString :=
  ((c.evaln k 0).map decodeBitsNatD).getD []

theorem decodeBitsNatD_encodeBitsNat (x : BitString) :
    decodeBitsNatD (encodeBitsNat x) = x := by simp [decodeBitsNatD,decodeBitsNat,encodeBitsNat]

theorem decodeBitsNatD_primrec : Primrec decodeBitsNatD := by
  exact Primrec.option_getD.comp Primrec.decode (Primrec.const [])

theorem boundedInput_primrec : Primrec (fun p : ℕ × Code => boundedInput p.1 p.2) := by
  have h : Primrec (fun p : ℕ × Code => p.2.evaln p.1 0) :=
    Code.primrec_evaln.comp (Primrec.id.pair (Primrec.const 0))
  exact Primrec.option_getD.comp
    ((Primrec.option_map₁ decodeBitsNatD_primrec).comp h) (Primrec.const [])

theorem boundedInput_computable (k : ℕ) : Computable (boundedInput k) :=
  (boundedInput_primrec.comp ((Primrec.const k).pair Primrec.id)).to_comp

theorem boundedInput_sound {k : ℕ} {c : Code} {n : ℕ}
    (hn : n ∈ c.evaln k 0) : boundedInput k c = selfInput c := by
  classical
  have hm := Code.evaln_sound hn
  have hd : (c.eval 0).Dom := (Part.dom_iff_mem).mpr ⟨n,hm⟩
  unfold selfInput
  rw [dif_pos hd, Part.get_eq_of_mem hm hd]
  unfold boundedInput
  rw [Option.mem_def] at hn
  rw [hn]
  rfl

theorem boundedInput_diverges {c : Code} (h : ¬ (c.eval 0).Dom) (k : ℕ) :
    boundedInput k c = selfInput c := by
  classical
  unfold boundedInput selfInput
  rw [dif_neg h]
  cases he : c.evaln k 0 with
  | none => rfl
  | some n =>
    exfalso
    apply h
    exact (Part.dom_iff_mem).mpr ⟨n,Code.evaln_sound (by rw [he]; simp)⟩

theorem boundedInput_eventual_exact (c : Code) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, boundedInput k c = selfInput c := by
  classical
  by_cases h : (c.eval 0).Dom
  · obtain ⟨n,hn⟩ := (Part.dom_iff_mem).mp h
    obtain ⟨k₀,hk₀⟩ := Code.evaln_complete.mp hn
    exact ⟨k₀, fun k hk => boundedInput_sound (Code.evaln_mono hk hk₀)⟩
  · exact ⟨0,fun k _ => boundedInput_diverges h k⟩

/-- A computable postprocessor of the bounded semantic input is an actual
computable compiler. This does not assume that an arbitrary historical
Cook–Levin postprocessor has itself been proved computable. -/
theorem boundedCompiler_computable (F : BitString → ℕ) (hF : Computable F) (k : ℕ) :
    Computable (fun c => F (boundedInput k c)) :=
  hF.comp (boundedInput_computable k)

theorem boundedCompiler_eventual_exact (F : BitString → ℕ) (c : Code) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, F (boundedInput k c) = F (selfInput c) := by
  obtain ⟨k₀,hk₀⟩ := boundedInput_eventual_exact c
  exact ⟨k₀, fun k hk => congrArg F (hk₀ k hk)⟩

#print axioms decodeBitsNatD_encodeBitsNat
#print axioms decodeBitsNatD_primrec
#print axioms boundedInput_primrec
#print axioms boundedInput_computable
#print axioms boundedInput_sound
#print axioms boundedInput_diverges
#print axioms boundedInput_eventual_exact
#print axioms boundedCompiler_computable
#print axioms boundedCompiler_eventual_exact
end ATK.BoundedSemanticCompilerRepair
