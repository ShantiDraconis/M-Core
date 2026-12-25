/- Exact historical declaration slices with verified finite extensionality and noncomputable inverse.
   These are not a proof of a complexity lower bound and do not validate the full historic semantic files. -/
import MCore.Real.CanonicalFinalProof
import MCore.Real.CanonicalCircuitBits

namespace MCore.Real.PNPDiscovery
open CanonicalFinalProof CanonicalCircuitBits
structure TransitionRow (qCount : Nat) where
  nextState : Fin (qCount + 1)
  writeSymbol : Fin 3
  direction : Fin 3
  deriving DecidableEq

/-- Fully finite operational description of a normalized candidate. -/
structure FiniteCandidateDescription where
  stateCount : Nat
  initial : Fin (stateCount + 1)
  transitionTable :
    Fin (stateCount + 1) → Fin 3 →
      TransitionRow stateCount
  haltingTable : Fin (stateCount + 1) → Bool
  acceptingTable : Fin (stateCount + 1) → Bool
  clockCoefficient : Nat
  clockExponent : Nat


def boolWord : Bool → Nat
  | false => 0
  | true => 1
def transitionRowWords
    {qCount : Nat}
    (r : TransitionRow qCount) : List Nat :=
  [r.nextState.val, r.writeSymbol.val, r.direction.val]

@[simp] theorem transitionRowWords_length
    {qCount : Nat}
    (r : TransitionRow qCount) :
    (transitionRowWords r).length = 3 := by
  rfl

/-- State-major, symbol-minor ordering of the finite transition table. -/
def transitionTableWords
    (D : FiniteCandidateDescription) : List Nat :=
  (List.ofFn fun q : Fin (D.stateCount + 1) =>
    (List.ofFn fun s : Fin 3 =>
      transitionRowWords (D.transitionTable q s)).flatten).flatten

def haltingTableWords
    (D : FiniteCandidateDescription) : List Nat :=
  (List.ofFn D.haltingTable).map boolWord

def acceptingTableWords
    (D : FiniteCandidateDescription) : List Nat :=
  (List.ofFn D.acceptingTable).map boolWord

/-- Complete finite word-level Gödel payload.
Header: stateCount, initial state, polynomial coefficient, exponent.
Then transition, halting and accepting tables. -/
def finiteDescriptionWords
    (D : FiniteCandidateDescription) : List Nat :=
  [D.stateCount,
   D.initial.val,
   D.clockCoefficient,
   D.clockExponent] ++
  transitionTableWords D ++
  haltingTableWords D ++
  acceptingTableWords D

def DependentFiniteTableExtensionality : Prop :=
  ∀ A B : FiniteCandidateDescription,
    A.stateCount = B.stateCount →
    HEq (transitionTableWords A) (transitionTableWords B) →
    HEq (haltingTableWords A) (haltingTableWords B) →
    HEq (acceptingTableWords A) (acceptingTableWords B) →
    A.initial.val = B.initial.val →
    A.clockCoefficient = B.clockCoefficient →
    A.clockExponent = B.clockExponent →
    A = B


end MCore.Real.PNPDiscovery

namespace MCore.Real.PNPDiscovery
open CanonicalFinalProof CanonicalCircuitBits

private theorem flatten_blocks_inj {n : Nat} (f g : Fin n → List Nat)
    (hl : ∀ i, (f i).length = (g i).length)
    (h : (List.ofFn f).flatten = (List.ofFn g).flatten) : f = g := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons] at h
    have htake := congrArg (List.take (f 0).length) h
    have h0 : f 0 = g 0 := by
      have lhs : (f 0 ++ (List.ofFn (fun i : Fin n => f i.succ)).flatten).take (f 0).length = f 0 := by
        simpa using (List.take_append (l₁ := f 0) (l₂ := (List.ofFn (fun i : Fin n => f i.succ)).flatten) 0)
      have rhs : (g 0 ++ (List.ofFn (fun i : Fin n => g i.succ)).flatten).take (f 0).length = g 0 := by
        rw [hl 0]
        simpa using (List.take_append (l₁ := g 0) (l₂ := (List.ofFn (fun i : Fin n => g i.succ)).flatten) 0)
      rw [lhs, rhs] at htake
      exact htake
    rw [h0] at h
    have ht := List.append_cancel_left h
    have hs := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hl i.succ) ht
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun hs j

private theorem row_words_inj {q : Nat} (r s : TransitionRow q)
    (h : transitionRowWords r = transitionRowWords s) : r = s := by
  cases r with | mk a b c =>
    cases s with | mk d e f =>
      simp [transitionRowWords] at h
      obtain ⟨h1,h2,h3⟩ := h
      have h1' := Fin.ext h1
      have h2' := Fin.ext h2
      have h3' := Fin.ext h3
      subst d; subst e; subst f; rfl

private theorem boolword_tables_inj {n : Nat} (f g : Fin n → Bool)
    (h : (List.ofFn f).map boolWord = (List.ofFn g).map boolWord) : f = g := by
  funext i
  have hi : i.val < ((List.ofFn f).map boolWord).length := by simpa using i.isLt
  have hj : i.val < ((List.ofFn g).map boolWord).length := by simpa using i.isLt
  have hv : ((List.ofFn f).map boolWord)[i.val] = ((List.ofFn g).map boolWord)[i.val] := by
    have hopt := congrArg (fun xs : List Nat => xs[i.val]?) h
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq] using hopt
  simp only [List.getElem_map, List.getElem_ofFn] at hv
  cases hf : f i <;> cases hg : g i <;> simp_all [boolWord]

private theorem transition_block_length {q : Nat} (f : Fin 3 → TransitionRow q) :
    ((List.ofFn fun s => transitionRowWords (f s)).flatten).length = 9 := by
  simp [List.ofFn_succ, transitionRowWords]

theorem dependentFiniteTableExtensionality_closed : DependentFiniteTableExtensionality := by
  intro A B hs ht hh ha hi hc he
  cases A with | mk n initial trans halt accept coeff exp =>
    cases B with | mk m initial' trans' halt' accept' coeff' exp' =>
      simp only at hs hi hc he
      subst m
      have hii : initial = initial' := Fin.ext hi
      have hhh : halt = halt' := boolword_tables_inj halt halt' (eq_of_heq hh)
      have haa : accept = accept' := boolword_tables_inj accept accept' (eq_of_heq ha)
      have htr := eq_of_heq ht
      change (List.ofFn fun q => (List.ofFn fun s => transitionRowWords (trans q s)).flatten).flatten =
        (List.ofFn fun q => (List.ofFn fun s => transitionRowWords (trans' q s)).flatten).flatten at htr
      have hb := flatten_blocks_inj _ _ (fun i => (transition_block_length (trans i)).trans (transition_block_length (trans' i)).symm) htr
      have htt : trans = trans' := by
        funext i j
        have hq := congrFun hb i
        have hr := flatten_blocks_inj (fun k => transitionRowWords (trans i k)) (fun k => transitionRowWords (trans' i k)) (fun k => rfl) hq
        exact row_words_inj _ _ (congrFun hr j)
      subst initial'; subst halt'; subst accept'; subst trans'; subst coeff'; subst exp'
      rfl
#print axioms dependentFiniteTableExtensionality_closed
end MCore.Real.PNPDiscovery
namespace MCore.Real.PNPDiscovery
open CanonicalFinalProof CanonicalCircuitBits

private theorem split_equal_length_append (a b c d : List Nat)
    (hl : a.length = b.length) (h : a ++ c = b ++ d) : a = b ∧ c = d := by
  have ht := congrArg (List.take a.length) h
  have h1 : (a ++ c).take a.length = a := by simpa using (List.take_append (l₁:=a) (l₂:=c) 0)
  have h2 : (b ++ d).take a.length = b := by rw [hl]; simpa using (List.take_append (l₁:=b) (l₂:=d) 0)
  rw [h1,h2] at ht
  subst b
  exact ⟨rfl, List.append_cancel_left h⟩

private theorem transitionTableWords_length_exact (D : FiniteCandidateDescription) :
    (transitionTableWords D).length = (D.stateCount + 1) * 9 := by
  unfold transitionTableWords
  rw [List.length_flatten]
  have hh : (List.ofFn fun q : Fin (D.stateCount+1) => (List.ofFn fun s : Fin 3 => transitionRowWords (D.transitionTable q s)).flatten).map List.length =
      List.replicate (D.stateCount+1) 9 := by
    apply List.ext_get
    · simp
    · intro i h1 h2
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
      exact transition_block_length _
  rw [hh]
  simp

theorem dependentExtensionality_implies_words_injective (H : DependentFiniteTableExtensionality) (A B : FiniteCandidateDescription)
    (h : finiteDescriptionWords A = finiteDescriptionWords B) : A = B := by
  let head (D : FiniteCandidateDescription) := [D.stateCount,D.initial.val,D.clockCoefficient,D.clockExponent]
  have h' : head A ++ (transitionTableWords A ++ (haltingTableWords A ++ acceptingTableWords A)) =
            head B ++ (transitionTableWords B ++ (haltingTableWords B ++ acceptingTableWords B)) := by
    simpa only [finiteDescriptionWords, head, List.append_assoc] using h
  have ⟨hhead,hbody⟩ := split_equal_length_append _ _ _ _ (by rfl) h'
  simp [head] at hhead
  obtain ⟨hs,hi,hc,he⟩ := hhead
  have ⟨htrans,hrest⟩ := split_equal_length_append _ _ _ _
    (by rw [transitionTableWords_length_exact,transitionTableWords_length_exact,hs]) hbody
  have ⟨hhalt,haccept⟩ := split_equal_length_append _ _ _ _
    (by simp [haltingTableWords,hs]) hrest
  exact H A B hs (heq_of_eq htrans) (heq_of_eq hhalt) (heq_of_eq haccept) hi hc he

theorem finite_words_injective_exact (A B : FiniteCandidateDescription)
    (h : finiteDescriptionWords A = finiteDescriptionWords B) : A = B :=
  dependentExtensionality_implies_words_injective dependentFiniteTableExtensionality_closed A B h

#print axioms finite_words_injective_exact
end MCore.Real.PNPDiscovery
namespace MCore.Real.PNPDiscovery
open CanonicalFinalProof CanonicalCircuitBits
structure FiniteDescriptionCodec where
  encode : FiniteCandidateDescription → BitString
  decode : BitString → Option FiniteCandidateDescription
  roundTrip :
    ∀ D : FiniteCandidateDescription,
      decode (encode D) = some D

def FiniteDescriptionCodecGap : Prop :=
  Nonempty FiniteDescriptionCodec


def encodeNatList (xs : List Nat) : BitString :=
  encodeNat xs.length ++ xs.flatMap encodeNat

/-- Parse exactly k unary naturals, returning the unconsumed bit tail. -/
def decodeNats : Nat → BitString → Option (List Nat × BitString)
  | 0, bits => some ([], bits)
  | k + 1, bits => do
      let (n, rest) ← decodeNat bits
      let (ns, tail) ← decodeNats k rest
      some (n :: ns, tail)

/-- Parsing an encoded concrete list prefix recovers that list and the
unchanged external tail. -/
theorem decodeNats_encode_append
    (xs : List Nat)
    (tail : BitString) :
    decodeNats xs.length
        (xs.flatMap encodeNat ++ tail) =
      some (xs, tail) := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      simp [decodeNats, List.flatMap_cons,
        List.append_assoc,
        decodeNat_encodeNat_append, ih]

def decodeNatList
    (bits : BitString) :
    Option (List Nat × BitString) := do
  let (k, rest) ← decodeNat bits
  decodeNats k rest

theorem decodeNatList_encode_append
    (xs : List Nat)
    (tail : BitString) :
    decodeNatList (encodeNatList xs ++ tail) =
      some (xs, tail) := by
  unfold encodeNatList decodeNatList
  rw [List.append_assoc]
  rw [decodeNat_encodeNat_append]
  exact decodeNats_encode_append xs tail

theorem decodeNatList_encode
    (xs : List Nat) :
    decodeNatList (encodeNatList xs) =
      some (xs, []) := by
  simpa using decodeNatList_encode_append xs []


def encodeFiniteDescription
    (D : FiniteCandidateDescription) : BitString :=
  encodeNatList (finiteDescriptionWords D)

structure FiniteTableReconstructor where
  reconstruct :
    List Nat → Option FiniteCandidateDescription
  exact :
    ∀ D : FiniteCandidateDescription,
      reconstruct (finiteDescriptionWords D) = some D

def FiniteTableReconstructorGap : Prop :=
  Nonempty FiniteTableReconstructor

/-- A table reconstructor immediately closes the earlier finite-description
codec gap; serialization contributes no further open mathematics. -/
def codecOfReconstructor
    (R : FiniteTableReconstructor) :
    FiniteDescriptionCodec where
  encode := encodeFiniteDescription
  decode := fun bits => do
    let (words, tail) ← decodeNatList bits
    if tail = [] then
      R.reconstruct words
    else
      none
  roundTrip := by
    intro D
    unfold encodeFiniteDescription
    rw [decodeNatList_encode]
    simp [R.exact D]

theorem reconstructor_closes_codec
    (H : FiniteTableReconstructorGap) :
    FiniteDescriptionCodecGap := by
  rcases H with ⟨R⟩
  exact ⟨codecOfReconstructor R⟩



noncomputable def exactFiniteTableReconstructor : FiniteTableReconstructor := by
  classical
  exact {
    reconstruct := fun words => if h : ∃ D, finiteDescriptionWords D = words then some (Classical.choose h) else none
    exact := by
      intro D
      let h : ∃ E, finiteDescriptionWords E = finiteDescriptionWords D := ⟨D, rfl⟩
      have hs : Classical.choose h = D := finite_words_injective_exact _ _ (Classical.choose_spec h)
      simp [h, hs]
  }
theorem finiteTableReconstructorGap_closed : FiniteTableReconstructorGap := ⟨exactFiniteTableReconstructor⟩
theorem finiteDescriptionCodecGap_closed : FiniteDescriptionCodecGap := reconstructor_closes_codec finiteTableReconstructorGap_closed
#print axioms finiteTableReconstructorGap_closed
#print axioms finiteDescriptionCodecGap_closed
end MCore.Real.PNPDiscovery

