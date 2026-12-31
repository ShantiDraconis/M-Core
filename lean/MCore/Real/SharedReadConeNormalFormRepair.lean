import MCore.Real.CanonicalCircuitBits
import MCore.Real.CanonicalFinalProof
namespace MCore.Real.SharedReadConeNormalFormRepair
open CircuitK1 CanonicalFinalProof CanonicalCircuitBits
/- Exact concrete definitions from historical 3b2edfd74d, with only namespace
and narrow imports changed. The reduction projection is the definitional
normal form of the original complementSemanticReduction.reduce. The full
historical import chain is not yet replayed; no master status promotion. -/
structure NTMLiteral where
  var : Nat
  positive : Bool
  deriving DecidableEq, Repr

abbrev NTMClause := List NTMLiteral

abbrev NTMCNF := List NTMClause

def ntmPos (v : Nat) : NTMLiteral := { var := v, positive := true }

def ntmNeg (v : Nat) : NTMLiteral := { var := v, positive := false }

def ntmLiteralCircuit (l : NTMLiteral) : Circuit :=
  if l.positive then .input l.var else .not (.input l.var)

def ntmClauseCircuit : NTMClause -> Circuit
  | [] => .const false
  | l :: ls => .or (ntmLiteralCircuit l) (ntmClauseCircuit ls)

def ntmCNFCircuit : NTMCNF -> Circuit
  | [] => .const true
  | c :: cs => .and (ntmClauseCircuit c) (ntmCNFCircuit cs)

def evalNTMLiteral (sigma : Assignment) (l : NTMLiteral) : Bool :=
  if l.positive then sigma l.var else !(sigma l.var)

def evalNTMClause (sigma : Assignment) : NTMClause -> Bool
  | [] => false
  | l :: ls => Bool.or (evalNTMLiteral sigma l) (evalNTMClause sigma ls)

def evalNTMCNF (sigma : Assignment) : NTMCNF -> Bool
  | [] => true
  | c :: cs => Bool.and (evalNTMClause sigma c) (evalNTMCNF sigma cs)

def ntmAlphabet : List (Option Bool) :=
  [none, some false, some true]

def ntmSymbolCode : Option Bool -> Nat
  | none => 0
  | some false => 1
  | some true => 2

def ntmRadius (x : BitString) (t : Nat) : Nat :=
  x.length + t + 1

def ntmStateCount (M : PolyNTMCandidate) : Nat :=
  M.stateCount + 1

def ntmStateSlots (M : PolyNTMCandidate) (t : Nat) : Nat :=
  (t + 1) * ntmStateCount M

def ntmHeadBase (M : PolyNTMCandidate) (t : Nat) : Nat :=
  ntmStateSlots M t

def ntmLeftBase (M : PolyNTMCandidate) (x : BitString) (t : Nat) : Nat :=
  ntmHeadBase M t + (t + 1) * 3

def ntmRightBase (M : PolyNTMCandidate) (x : BitString) (t : Nat) : Nat :=
  ntmLeftBase M x t + (t + 1) * ntmRadius x t * 3

def ntmChoiceBase (M : PolyNTMCandidate) (x : BitString) (t : Nat) : Nat :=
  ntmRightBase M x t + (t + 1) * ntmRadius x t * 3

def ntmStateVar
    (M : PolyNTMCandidate) (t s : Nat)
    (q : Fin (M.stateCount + 1)) : Nat :=
  s * ntmStateCount M + q.val

def ntmHeadVar
    (M : PolyNTMCandidate) (t s : Nat)
    (a : Option Bool) : Nat :=
  ntmHeadBase M t + s * 3 + ntmSymbolCode a

def ntmLeftVar
    (M : PolyNTMCandidate) (x : BitString) (t s i : Nat)
    (a : Option Bool) : Nat :=
  ntmLeftBase M x t +
    (s * ntmRadius x t + i) * 3 + ntmSymbolCode a

def ntmRightVar
    (M : PolyNTMCandidate) (x : BitString) (t s i : Nat)
    (a : Option Bool) : Nat :=
  ntmRightBase M x t +
    (s * ntmRadius x t + i) * 3 + ntmSymbolCode a

def ntmBranchBound (M : PolyNTMCandidate) : Nat :=
  (((List.ofFn fun q : Fin (M.stateCount + 1) => q).flatMap fun q =>
      ntmAlphabet.map fun a => (M.machine.transition q a).length)).foldl Nat.max 0

def ntmChoiceVar
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1))
    (a : Option Bool) (j : Nat) : Nat :=
  ntmChoiceBase M x t +
    ((((s * ntmStateCount M + q.val) * 3 + ntmSymbolCode a) *
      (ntmBranchBound M + 1)) + j)

def ntmLitFor (v : Nat) (value : Bool) : NTMLiteral :=
  if value then ntmPos v else ntmNeg v

def ntmSetStateClauses
    (guard : NTMClause)
    (M : PolyNTMCandidate)
    (t s : Nat)
    (target : Fin (M.stateCount + 1)) : NTMCNF :=
  List.ofFn fun q : Fin (M.stateCount + 1) =>
    guard ++ [ntmLitFor (ntmStateVar M t s q) (decide (q = target))]

def ntmSetSymbolClauses
    (guard : NTMClause)
    (varAt : Option Bool -> Nat)
    (target : Option Bool) : NTMCNF :=
  ntmAlphabet.map fun a =>
    guard ++ [ntmLitFor (varAt a) (decide (a = target))]

def ntmCopySymbolClauses
    (guard : NTMClause)
    (oldVar newVar : Option Bool -> Nat) : NTMCNF :=
  ntmAlphabet.flatMap fun a =>
    [ guard ++ [ntmNeg (oldVar a), ntmPos (newVar a)]
    , guard ++ [ntmPos (oldVar a), ntmNeg (newVar a)] ]

def ntmCopyLeftAll
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat) : NTMCNF :=
  (List.range (ntmRadius x t)).flatMap fun i =>
    ntmCopySymbolClauses guard
      (ntmLeftVar M x t s i)
      (ntmLeftVar M x t (s + 1) i)

def ntmCopyRightAll
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat) : NTMCNF :=
  (List.range (ntmRadius x t)).flatMap fun i =>
    ntmCopySymbolClauses guard
      (ntmRightVar M x t s i)
      (ntmRightVar M x t (s + 1) i)

def ntmSetLeftCell
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s i : Nat)
    (target : Option Bool) : NTMCNF :=
  ntmSetSymbolClauses guard (ntmLeftVar M x t s i) target

def ntmSetRightCell
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s i : Nat)
    (target : Option Bool) : NTMCNF :=
  ntmSetSymbolClauses guard (ntmRightVar M x t s i) target

def ntmCopyLeftCell
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t : Nat)
    (oldS oldI newS newI : Nat) : NTMCNF :=
  ntmCopySymbolClauses guard
    (ntmLeftVar M x t oldS oldI)
    (ntmLeftVar M x t newS newI)

def ntmCopyRightCell
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t : Nat)
    (oldS oldI newS newI : Nat) : NTMCNF :=
  ntmCopySymbolClauses guard
    (ntmRightVar M x t oldS oldI)
    (ntmRightVar M x t newS newI)

def ntmCopyHeadCell
    (guard : NTMClause)
    (M : PolyNTMCandidate) (t oldS newS : Nat) : NTMCNF :=
  ntmCopySymbolClauses guard
    (ntmHeadVar M t oldS)
    (ntmHeadVar M t newS)

def ntmInitialCNF
    (M : PolyNTMCandidate) (x : BitString) (t : Nat) : NTMCNF :=
  let tape := inputTape x
  ntmSetStateClauses [] M t 0 M.machine.initial ++
  ntmSetSymbolClauses [] (ntmHeadVar M t 0) tape.head ++
  (List.range (ntmRadius x t)).flatMap (fun i =>
    ntmSetLeftCell [] M x t 0 i
      (tape.left.getD i M.machine.blank)) ++
  (List.range (ntmRadius x t)).flatMap (fun i =>
    ntmSetRightCell [] M x t 0 i
      (tape.right.getD i M.machine.blank))

def ntmIndexedTransitionsAux
    {State Symbol : Type} :
    Nat -> List (State × Symbol × Direction) ->
      List (Nat × (State × Symbol × Direction))
  | _, [] => []
  | j, tr :: rest => (j, tr) :: ntmIndexedTransitionsAux (j + 1) rest

def ntmIndexedTransitions
    {State Symbol : Type}
    (ts : List (State × Symbol × Direction)) :
    List (Nat × (State × Symbol × Direction)) :=
  ntmIndexedTransitionsAux 0 ts

def ntmChoiceGuardCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) (j : Nat) : NTMCNF :=
  let c := ntmChoiceVar M x t s q a j
  [ [ntmNeg c, ntmPos (ntmStateVar M t s q)]
  , [ntmNeg c, ntmPos (ntmHeadVar M t s a)] ]

def ntmGuardChoiceClause
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) : NTMClause :=
  [ntmNeg (ntmStateVar M t s q), ntmNeg (ntmHeadVar M t s a)] ++
    (ntmIndexedTransitions (M.machine.transition q a)).map
      (fun p => ntmPos (ntmChoiceVar M x t s q a p.1))

def ntmAtMostOneChoiceCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) : NTMCNF :=
  let ids := (ntmIndexedTransitions (M.machine.transition q a)).map Prod.fst
  ids.flatMap fun j =>
    ids.flatMap fun k =>
      if j < k then
        [[ntmNeg (ntmChoiceVar M x t s q a j),
          ntmNeg (ntmChoiceVar M x t s q a k)]]
      else []

def ntmStayEffectCNF
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (qNext : Fin (M.stateCount + 1))
    (write : Option Bool) : NTMCNF :=
  ntmSetStateClauses guard M t (s + 1) qNext ++
  ntmSetSymbolClauses guard (ntmHeadVar M t (s + 1)) write ++
  ntmCopyLeftAll guard M x t s ++
  ntmCopyRightAll guard M x t s

def ntmLeftEffectCNF
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (qNext : Fin (M.stateCount + 1))
    (write : Option Bool) : NTMCNF :=
  let r := ntmRadius x t
  let shiftedLeft :=
    (List.range (r - 1)).flatMap fun i =>
      ntmCopyLeftCell guard M x t s (i + 1) (s + 1) i
  let shiftedRight :=
    (List.range (r - 1)).flatMap fun i =>
      ntmCopyRightCell guard M x t s i (s + 1) (i + 1)
  ntmSetStateClauses guard M t (s + 1) qNext ++
  ntmCopySymbolClauses guard
    (ntmLeftVar M x t s 0)
    (ntmHeadVar M t (s + 1)) ++
  shiftedLeft ++
  ntmSetLeftCell guard M x t (s + 1) (r - 1) M.machine.blank ++
  ntmSetRightCell guard M x t (s + 1) 0 write ++
  shiftedRight

def ntmRightEffectCNF
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (qNext : Fin (M.stateCount + 1))
    (write : Option Bool) : NTMCNF :=
  let r := ntmRadius x t
  let shiftedLeft :=
    (List.range (r - 1)).flatMap fun i =>
      ntmCopyLeftCell guard M x t s i (s + 1) (i + 1)
  let shiftedRight :=
    (List.range (r - 1)).flatMap fun i =>
      ntmCopyRightCell guard M x t s (i + 1) (s + 1) i
  ntmSetStateClauses guard M t (s + 1) qNext ++
  ntmCopySymbolClauses guard
    (ntmRightVar M x t s 0)
    (ntmHeadVar M t (s + 1)) ++
  ntmSetLeftCell guard M x t (s + 1) 0 write ++
  shiftedLeft ++
  shiftedRight ++
  ntmSetRightCell guard M x t (s + 1) (r - 1) M.machine.blank

def ntmChoiceEffectCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool)
    (entry : Nat × (Fin (M.stateCount + 1) × Option Bool × Direction)) : NTMCNF :=
  let j := entry.1
  let tr := entry.2
  let guard := [ntmNeg (ntmChoiceVar M x t s q a j)]
  match tr with
  | (qNext, write, .stay) =>
      ntmStayEffectCNF guard M x t s qNext write
  | (qNext, write, .left) =>
      ntmLeftEffectCNF guard M x t s qNext write
  | (qNext, write, .right) =>
      ntmRightEffectCNF guard M x t s qNext write

def ntmHaltedStutterCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) : NTMCNF :=
  let guard := [ntmNeg (ntmStateVar M t s q), ntmNeg (ntmHeadVar M t s a)]
  ntmSetStateClauses guard M t (s + 1) q ++
  ntmCopyHeadCell guard M t s (s + 1) ++
  ntmCopyLeftAll guard M x t s ++
  ntmCopyRightAll guard M x t s

def ntmActiveChoiceCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) : NTMCNF :=
  let entries := ntmIndexedTransitions (M.machine.transition q a)
  [ntmGuardChoiceClause M x t s q a] ++
  entries.flatMap (fun p => ntmChoiceGuardCNF M x t s q a p.1) ++
  ntmAtMostOneChoiceCNF M x t s q a ++
  entries.flatMap (fun p => ntmChoiceEffectCNF M x t s q a p)

def ntmTransitionCaseCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) : NTMCNF :=
  if M.machine.accepting q || M.machine.rejecting q then
    ntmHaltedStutterCNF M x t s q a
  else
    ntmActiveChoiceCNF M x t s q a

def ntmTransitionStepCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat) : NTMCNF :=
  (List.ofFn fun q : Fin (M.stateCount + 1) =>
    ntmAlphabet.flatMap fun a =>
      ntmTransitionCaseCNF M x t s q a).flatten

def ntmTransitionsCNF
    (M : PolyNTMCandidate) (x : BitString) (t : Nat) : NTMCNF :=
  (List.range t).flatMap fun s =>
    ntmTransitionStepCNF M x t s

def ntmAcceptingStateLits
    (M : PolyNTMCandidate) (t : Nat) : NTMClause :=
  (List.ofFn fun q : Fin (M.stateCount + 1) => q).filterMap fun q =>
    if M.machine.accepting q = true then
      some (ntmPos (ntmStateVar M t t q))
    else none

def ntmFinalAcceptanceCNF
    (M : PolyNTMCandidate) (t : Nat) : NTMCNF :=
  [ntmAcceptingStateLits M t]

def boundedExecTableauCNF_NTM
    (M : PolyNTMCandidate) (x : BitString) (t : Nat) : NTMCNF :=
  ntmInitialCNF M x t ++
  ntmTransitionsCNF M x t ++
  ntmFinalAcceptanceCNF M t

def boundedExecCircuit_NTM
    (M : PolyNTMCandidate) (x : BitString) (t : Nat) : Circuit :=
  ntmCNFCircuit (boundedExecTableauCNF_NTM M x t)

def DeclaredHalts
    (M : PolyDTMCandidate)
    (x : BitString) : Prop :=
  M.machine.HaltsWithin
    (M.timeBound x.length)
    (initialTMConfig M.machine x)

def DeclaredClockTotal
    (M : PolyDTMCandidate) : Prop :=
  ∀ x : BitString, DeclaredHalts M x

def complementToNTM
    (candidate : PolyDTMCandidate) :
    NTM (Fin (candidate.stateCount + 1)) (Option Bool) :=
  { initial := candidate.machine.initial
    blank := candidate.machine.blank
    transition := fun q symbol => [candidate.machine.transition q symbol]
    accepting := fun q =>
      Bool.and (candidate.machine.halting q) (!(candidate.accepting q))
    rejecting := fun q =>
      Bool.and (candidate.machine.halting q) (candidate.accepting q) }

def complementToNTMCandidate
    (candidate : PolyDTMCandidate) :
    PolyNTMCandidate :=
  { stateCount := candidate.stateCount
    machine := complementToNTM candidate
    blank_none := candidate.blank_none
    timeBound := candidate.timeBound
    time_poly := candidate.time_poly }

@[simp] theorem length_ntmSetSymbolClauses
    (varAt : Option Bool → Nat)
    (target : Option Bool) :
    (ntmSetSymbolClauses [] varAt target).length = 3 := by
  simp [ntmSetSymbolClauses, ntmAlphabet]

@[simp] theorem length_initial_left_block
    (M : PolyNTMCandidate)
    (x : BitString)
    (t : Nat) :
    ((List.range (ntmRadius x t)).flatMap (fun i =>
      ntmSetLeftCell [] M x t 0 i
        ((inputTape x).left.getD i M.machine.blank))).length =
      3 * ntmRadius x t := by
  simp [ntmSetLeftCell, length_ntmSetSymbolClauses, List.map_const', List.sum_replicate_nat, Nat.mul_comm]


def reductionMap (M : PolyDTMCandidate) (_hTotal : DeclaredClockTotal M) : BitString → BitString :=
  fun x => encodeCircuit (boundedExecCircuit_NTM (complementToNTMCandidate M) x (M.timeBound x.length))
def orbit
    (M : PolyDTMCandidate)
    (hTotal : DeclaredClockTotal M)
    (seed : BitString) :
    Nat → BitString
  | 0 => seed
  | n + 1 => reductionMap M hTotal (orbit M hTotal seed n)

def SharedReadConePrefix
    (M : PolyDTMCandidate)
    (x y : BitString) : Nat :=
  Nat.min (M.timeBound x.length) (M.timeBound y.length) + 1

def OddSharedReadConeCollision
    (M : PolyDTMCandidate)
    (hTotal : DeclaredClockTotal M) : Prop :=
  ∃ seed : BitString, ∃ i d : Nat,
    let x := orbit M hTotal seed i
    let y := orbit M hTotal seed (i + (2 * d + 1))
    x.take (SharedReadConePrefix M x y) =
      y.take (SharedReadConePrefix M x y)

def SharedReadConeCollisionProducer : Prop :=
  ∀ M : PolyDTMCandidate, ∀ hTotal : DeclaredClockTotal M,
    OddSharedReadConeCollision M hTotal

/-- The genuine historical concrete complemented tableau map strictly
expands its encoded input, independently of correctness of the candidate. -/
theorem actual_reduction_strictly_expands
    (M : PolyDTMCandidate) (hTotal : DeclaredClockTotal M) (x : BitString) :
    x.length < (reductionMap M hTotal x).length := by
  let N := complementToNTMCandidate M
  let t := M.timeBound x.length
  have h1 : x.length < (ntmInitialCNF N x t).length := by
    have hleft := length_initial_left_block N x t
    unfold ntmInitialCNF
    simp only [List.length_append]
    rw [hleft]
    unfold ntmRadius
    omega
  have h2 : (ntmInitialCNF N x t).length ≤
      (boundedExecTableauCNF_NTM N x t).length := by
    simp [boundedExecTableauCNF_NTM]
  have count (F : NTMCNF) : F.length ≤ (encodeCircuit (ntmCNFCircuit F)).length := by
    induction F with
    | nil => simp
    | cons a F ih =>
      simp only [List.length_cons,ntmCNFCircuit,encodeCircuit,List.length_append]
      omega
  change x.length < (encodeCircuit (ntmCNFCircuit (boundedExecTableauCNF_NTM N x t))).length
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (count _))

theorem actual_orbit_strict_length
    (M : PolyDTMCandidate) (hTotal : DeclaredClockTotal M)
    (seed : BitString) (i d : Nat) :
    (orbit M hTotal seed i).length <
      (orbit M hTotal seed (i + d + 1)).length := by
  induction d with
  | zero =>
    simp only [Nat.add_zero,orbit]
    exact actual_reduction_strictly_expands M hTotal _
  | succ d ih =>
    have h := actual_reduction_strictly_expands M hTotal (orbit M hTotal seed (i+d+1))
    exact Nat.lt_trans ih h

/-- Exact finite read-cone obstruction: a prefix longer than the shorter
word cannot coincide with that of a strictly longer word. -/
theorem take_distinguishes_length {x y : List Bool} {k : Nat}
    (hxy : x.length < y.length) (hk : x.length < k) :
    x.take k ≠ y.take k := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_take] at hlen
  rw [Nat.min_eq_right (Nat.le_of_lt hk)] at hlen
  rw [Nat.min_def] at hlen
  split at hlen <;> omega

theorem no_shared_collision_of_long_clock
    (M : PolyDTMCandidate) (hTotal : DeclaredClockTotal M)
    (hc : ∀ n, n ≤ M.timeBound n) :
    ¬ OddSharedReadConeCollision M hTotal := by
  rintro ⟨seed,i,d,hCone⟩
  dsimp at hCone
  let x := orbit M hTotal seed i
  let y := orbit M hTotal seed (i + (2*d+1))
  have hxy : x.length < y.length := by
    simpa [x,y,Nat.add_assoc] using actual_orbit_strict_length M hTotal seed i (2*d)
  have hk : x.length < SharedReadConePrefix M x y := by
    unfold SharedReadConePrefix
    have hx := hc x.length
    have hy := hc y.length
    have hh : x.length ≤ Nat.min (M.timeBound x.length) (M.timeBound y.length) := Nat.le_min.mpr ⟨hx, by omega⟩
    omega
  exact take_distinguishes_length hxy hk hCone

/-- This total DTM does no work, yet its polynomial declared clock is long
enough to refute the uniform shared-cone producer. -/
def longClockHalted : PolyDTMCandidate where
  stateCount := 0
  machine := {
    initial := 0
    blank := none
    transition := fun q a => (q,a,.stay)
    halting := fun _ => true }
  blank_none := rfl
  accepting := fun _ => false
  timeBound := fun n => n
  time_poly := ⟨1,1,by intro n; simp⟩

theorem longClockHalted_total : DeclaredClockTotal longClockHalted := by
  intro x
  cases x <;> rfl

theorem sharedReadConeProducer_refuted : ¬ SharedReadConeCollisionProducer := by
  intro H
  exact no_shared_collision_of_long_clock longClockHalted longClockHalted_total
    (fun n => Nat.le_refl n) (H _ longClockHalted_total)


/-- The counterexample has only one control state, hence every input
has the same terminal state. Failure of a sufficient prefix certificate
does not imply failure of the semantic recurrence. -/
theorem terminal_equal_despite_no_shared_cone :
    (∀ x y : BitString,
      (longClockHalted.machine.run (longClockHalted.timeBound x.length)
          (initialTMConfig longClockHalted.machine x)).state =
      (longClockHalted.machine.run (longClockHalted.timeBound y.length)
          (initialTMConfig longClockHalted.machine y)).state) ∧
      ¬ OddSharedReadConeCollision longClockHalted longClockHalted_total := by
  constructor
  · intro x y
    apply Fin.ext
    have hx := (longClockHalted.machine.run (longClockHalted.timeBound x.length)
          (initialTMConfig longClockHalted.machine x)).state.isLt
    have hy := (longClockHalted.machine.run (longClockHalted.timeBound y.length)
          (initialTMConfig longClockHalted.machine y)).state.isLt
    change _ < 1 at hx hy
    omega
  · exact no_shared_collision_of_long_clock _ _ (fun n => Nat.le_refl n)

end MCore.Real.SharedReadConeNormalFormRepair

#print axioms MCore.Real.SharedReadConeNormalFormRepair.actual_reduction_strictly_expands
#print axioms MCore.Real.SharedReadConeNormalFormRepair.actual_orbit_strict_length
#print axioms MCore.Real.SharedReadConeNormalFormRepair.take_distinguishes_length
#print axioms MCore.Real.SharedReadConeNormalFormRepair.no_shared_collision_of_long_clock
#print axioms MCore.Real.SharedReadConeNormalFormRepair.longClockHalted_total
#print axioms MCore.Real.SharedReadConeNormalFormRepair.sharedReadConeProducer_refuted
#print axioms MCore.Real.SharedReadConeNormalFormRepair.terminal_equal_despite_no_shared_cone
