import ATK.Termos
import ATK.FinalRootSystemWitness
import ATK.BSDContinuationBound
import ATK.Intersections.NS_YM_Contraction
import ATK.Intersections.Beal_BSD_Arithmetic
import ATK.Intersections.Hodge_BSD_Cycles
import ATK.Intersections.PNP_Beal_Discrete
import ATK.Intersections.NS_Hodge_Decomposition
import ATK.Intersections.Hodge_YM_Curvature
import ATK.Intersections.BSD_YM_Spectral

/-!
# Consolidated historical proof chain
Historical index: docs/FINAL_ROOT_RECOVERY_INDEX.json
Residual queue: docs/FINAL_ROOT_RESIDUAL_WORK_QUEUE.json
BSD certificates: certificates/bsd/LOCAL_EULER_0a765de.json,
certificates/bsd/GLOBAL_EULER_0c1587e.json.
Recovered witness source: 54a27637a1d1b9b918bfa0ea592d4af9296adeac.
Intersection source: 105658d2141fc065ec4d321ef52813bad16fb4fa.
The imports preserve historical proof terms rather than copying them.
RH is an explicit external input, not a newly asserted axiom.
No unconditional mathematical closure is claimed.
-/
namespace ATK.ConsolidatedProof
open ATK.Termos

theorem historical_witness : ATK.FinalRootSystemWitness.RecoveredWitness :=
  ATK.FinalRootSystemWitness.recovered_witness

theorem final_root_of_exact_terms (M : ATK.ClosedMath.Models)
    (rh : RH.produtor) (beal : Beal.produtor)
    (nsBridge : NS.ponteB3 M.ns) (ns : NS.produtorO3 M.ns)
    (pnpBridge : PNP.ponteB4 M.cx M.sat) (pnp : PNP.produtorO4 M.cx M.sat)
    (hodgeBridge : Hodge.ponteB5 M.hodge) (hodge : Hodge.produtorO5 M.hodge)
    (bsdBridge : BSD.ponteB6 M.bsd) (bsdRank : BSD.produtorO6 M.bsd)
    (bsdRefined : BSD.produtorO7 M.bsd)
    (ymBridge : YM.ponteB7 M.ym) (ym : YM.produtorO8 M.ym) :
    ATK.FinalRoot.Raiz M :=
  ATK.Termos.raiz_de_termos M rh beal nsBridge ns pnpBridge pnp
    hodgeBridge hodge bsdBridge bsdRank bsdRefined ymBridge ym

end ATK.ConsolidatedProof
#print axioms ATK.ConsolidatedProof.historical_witness
#print axioms ATK.ConsolidatedProof.final_root_of_exact_terms

namespace ATK.ConsolidatedProof
/-- Residual obligations are precisely those not discharged by available evidence. -/
def rigidCore {I : Type*} (U C : Set I) : Set I := U \ C

theorem rigidCore_empty_iff {I : Type*} (U C : Set I) :
    rigidCore U C = ∅ ↔ U ⊆ C := by
  classical
  constructor
  · intro h i hi
    by_contra hn
    have hm : i ∈ rigidCore U C := ⟨hi, hn⟩
    rw [h] at hm
    exact hm
  · intro h
    ext i
    constructor
    · intro hi
      exact (hi.2 (h hi.1)).elim
    · intro hi
      exact hi.elim

theorem rigidCore_antitone {I : Type*} (U C D : Set I) (h : C ⊆ D) :
    rigidCore U D ⊆ rigidCore U C :=
  fun _ hi => ⟨hi.1, fun hc => hi.2 (h hc)⟩

theorem closure_from_evidence {I : Type*} (U C : Set I) (P : I → Prop)
    (sound : ∀ i ∈ C, P i) (closed : rigidCore U C = ∅) :
    ∀ i ∈ U, P i :=
  fun i hi => sound i ((rigidCore_empty_iff U C).mp closed hi)
end ATK.ConsolidatedProof
#print axioms ATK.ConsolidatedProof.rigidCore_empty_iff
#print axioms ATK.ConsolidatedProof.rigidCore_antitone
#print axioms ATK.ConsolidatedProof.closure_from_evidence

namespace ATK.ConsolidatedProof
abbrev Problem := Fin 7
def combinations : Finset (Finset Problem) :=
  (Finset.univ : Finset Problem).powerset.erase ∅

theorem combination_count : combinations.card = 127 := by
  rw [combinations, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
    Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  decide

inductive EvidenceState (P : Prop) : Type
  | proved : P → EvidenceState P
  | refuted : (¬ P) → EvidenceState P
  | undetermined : EvidenceState P

theorem no_conflict {P : Prop} (p : P) (n : ¬ P) : False := n p

structure Transport {I : Type*} (P : I → Prop) where
  premises : Finset I
  target : I
  sound : (∀ i ∈ premises, P i) → P target

def deductiveClosure {I : Type*} (P : I → Prop)
    (R : Set (Transport P)) (C : Set I) : Set I :=
  {i | ∀ D : Set I, C ⊆ D →
    (∀ r ∈ R, (∀ j ∈ r.premises, j ∈ D) → r.target ∈ D) → i ∈ D}

theorem closure_sound {I : Type*} (P : I → Prop)
    (R : Set (Transport P)) (C : Set I) (h : ∀ i ∈ C, P i) :
    ∀ i ∈ deductiveClosure P R C, P i := by
  intro i hi
  exact hi {j | P j} h (fun r _ hr => r.sound hr)

theorem closure_mono {I : Type*} (P : I → Prop)
    (R : Set (Transport P)) (C D : Set I) (h : C ⊆ D) :
    deductiveClosure P R C ⊆ deductiveClosure P R D := by
  intro i hi E hDE hR
  exact hi E (h.trans hDE) hR

theorem residual_contract {I : Type*} (P : I → Prop)
    (R : Set (Transport P)) (U C D : Set I) (h : C ⊆ D) :
    rigidCore U (deductiveClosure P R D) ⊆
      rigidCore U (deductiveClosure P R C) :=
  rigidCore_antitone U _ _ (closure_mono P R C D h)

theorem global_from_empty_core {I : Type*} (P : I → Prop)
    (R : Set (Transport P)) (U C : Set I)
    (h : ∀ i ∈ C, P i)
    (empty : rigidCore U (deductiveClosure P R C) = ∅) :
    ∀ i ∈ U, P i :=
  closure_from_evidence U _ P (closure_sound P R C h) empty

def Shared {I : Type*} (O : Problem → Set I) (a b : Problem) := O a ∩ O b
def Specific {I : Type*} (O : Problem → Set I) (a : Problem) :=
  O a \ {i | ∃ b : Problem, b ≠ a ∧ i ∈ O b}
def Equivalent (P Q : Prop) := P ↔ Q
def Incompatible (P Q : Prop) := P ∧ Q → False
def Complementary (P Q R : Prop) := P ∧ Q → R
end ATK.ConsolidatedProof
#print axioms ATK.ConsolidatedProof.combination_count
#print axioms ATK.ConsolidatedProof.no_conflict
#print axioms ATK.ConsolidatedProof.closure_sound
#print axioms ATK.ConsolidatedProof.closure_mono
#print axioms ATK.ConsolidatedProof.residual_contract
#print axioms ATK.ConsolidatedProof.global_from_empty_core

namespace ATK.ConsolidatedProof
inductive ResidualNode where
  | rh | o2 | o3 | o4 | b5 | o5 | mod | b6 | o6 | o7 | b7 | o8 | core
  deriving DecidableEq, Repr

open ResidualNode in
instance : Fintype ResidualNode where
  elems := {rh, o2, o3, o4, b5, o5, mod, b6, o6, o7, b7, o8, core}
  complete x := by cases x <;> decide

open ResidualNode in
def requestedEdges : List (ResidualNode × ResidualNode) :=
  [(o4,o3),(b7,o4),(o8,b5),(o5,b6),(o7,b5),(o6,o3),
   (mod,o2),(o4,rh),(o2,rh),(mod,rh),(o4,o6),(o7,o7),
   (b7,rh),(o8,rh),(b5,rh),
   (o7,b6),(o7,o6),(b7,o8),(o5,b5),(o3,o3),
   (o4,b5),(o7,b7),(o6,b6)]

def allNodePairs : Finset (ResidualNode × ResidualNode) :=
  Finset.univ ×ˢ Finset.univ

def candidateEdge (a b : ResidualNode) : Prop :=
  (a,b) ∈ allNodePairs

theorem every_pair_candidate (a b : ResidualNode) :
    candidateEdge a b :=
  Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩

inductive EdgeEvidence (P : ResidualNode → Prop) (a b : ResidualNode) : Type
  | unknown
  | forward : (P a → P b) → EdgeEvidence P a b
  | equivalent : (P a ↔ P b) → EdgeEvidence P a b
  | incompatible : (P a → P b → False) → EdgeEvidence P a b

theorem self_transport (P : ResidualNode → Prop) (a : ResidualNode) :
    P a → P a := id

theorem pair_composition (P : ResidualNode → Prop) (a b c : ResidualNode)
    (h : P a → P b) (k : P b → P c) : P a → P c := k ∘ h

theorem complement_transport (P : ResidualNode → Prop) (a b c : ResidualNode)
    (h : P a → P b → P c) (ha : P a) (hb : P b) : P c := h ha hb
end ATK.ConsolidatedProof
#print axioms ATK.ConsolidatedProof.every_pair_candidate
#print axioms ATK.ConsolidatedProof.self_transport
#print axioms ATK.ConsolidatedProof.pair_composition
#print axioms ATK.ConsolidatedProof.complement_transport

namespace ATK.ConsolidatedProof
-- B2 is not a terminal node in the current residual ledger.
-- Preserve it separately until its exact historical signature is recovered.
inductive ExtendedNode where
  | existing : ResidualNode → ExtendedNode
  | b2
  deriving DecidableEq, Repr

instance : Fintype ExtendedNode where
  elems := {.existing .rh, .existing .o2, .existing .o3, .existing .o4, .existing .b5, .existing .o5, .existing .mod, .existing .b6, .existing .o6, .existing .o7, .existing .b7, .existing .o8, .existing .core, .b2}
  complete x := by
    cases x with
    | b2 => decide
    | existing x => cases x <;> decide

def extendedPairs : Finset (ExtendedNode × ExtendedNode) :=
  Finset.univ ×ˢ Finset.univ

theorem extended_pair_coverage (a b : ExtendedNode) :
    (a,b) ∈ extendedPairs :=
  Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩

def requestedB2Edge : ExtendedNode × ExtendedNode :=
  (.existing .o3, .b2)

end ATK.ConsolidatedProof
#print axioms ATK.ConsolidatedProof.extended_pair_coverage
