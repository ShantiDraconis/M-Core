import Mathlib.Data.Nat.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/- Source: HorizonPrime ProfiniteUniformity.lean, blob 498bca32c531e79087abbd66ad62ed3adf31adb9.
The exact initial definitions are retained in an isolated namespace. Earlier
UniformAlongPi was vacuous; it cannot prove the original tower convergence. -/
namespace ATK.ProfiniteUniformityRepair
structure ModLevel where
  modulus : ℕ
  pos : 0 < modulus

def LevelProperty := ModLevel → Prop

def UniformAlongPi (P : ModLevel → Prop) (C : ℝ) : Prop :=
  ∀ (level : ModLevel), P level → ∃ (bound : ℝ), bound ≤ C

def Tail (P : LevelProperty) : Prop :=
  ∃ level₀ : ModLevel, ∀ level : ModLevel,
    level.modulus ≥ level₀.modulus → P level

def Cofinal (P : LevelProperty) : Prop :=
  ∀ n : ℕ, ∃ level : ModLevel, n ≤ level.modulus ∧ P level

def Upward (P : LevelProperty) : Prop :=
  ∀ l m : ModLevel, l.modulus ≤ m.modulus → P l → P m

theorem original_uniform_vacuous (P : LevelProperty) (C : ℝ) :
    UniformAlongPi P C := fun _ _ => ⟨C, le_rfl⟩

theorem minimum_level : ∃ l : ModLevel, ∀ m : ModLevel, l.modulus ≤ m.modulus :=
  ⟨⟨1, by decide⟩, fun m => m.pos⟩

theorem tail_implies_cofinal {P : LevelProperty} (h : Tail P) : Cofinal P := by
  obtain ⟨l, hl⟩ := h
  intro n
  let m : ModLevel := ⟨max n l.modulus, lt_of_lt_of_le l.pos (le_max_right _ _)⟩
  exact ⟨m, le_max_left _ _, hl m (le_max_right _ _)⟩

theorem upward_nonempty_tail {P : LevelProperty} (hu : Upward P)
    (h : ∃ l, P l) : Tail P := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, fun m hm => hu l m hm hl⟩

theorem tail_iff_cofinal_of_upward {P : LevelProperty} (hu : Upward P) :
    Tail P ↔ Cofinal P := by
  refine ⟨tail_implies_cofinal, ?_⟩
  intro h
  obtain ⟨l, _, hl⟩ := h 1
  exact upward_nonempty_tail hu ⟨l, hl⟩

theorem upward_tail_iff_exists {P : LevelProperty} (hu : Upward P) :
    Tail P ↔ ∃ l, P l := by
  exact ⟨fun ⟨l, h⟩ => ⟨l, h l le_rfl⟩, upward_nonempty_tail hu⟩

theorem original_tower_convergence_false :
    ¬ (∀ P : LevelProperty, (∃ C, UniformAlongPi P C) → Tail P) := by
  intro h
  obtain ⟨l, hl⟩ := h (fun _ => False) ⟨0, original_uniform_vacuous _ _⟩
  exact hl l le_rfl

-- Actual observable, not an existential unrelated to it.
def UniformAbs (f : ModLevel → ℝ) (C : ℝ) : Prop :=
  ∀ l, |f l| ≤ C

theorem abs_bound_iff_two_sided (f : ModLevel → ℝ) (C : ℝ) :
    UniformAbs f C ↔ (∀ l, f l ≤ C) ∧ (∀ l, -C ≤ f l) := by
  constructor
  · intro h
    exact ⟨fun l => (abs_le.mp (h l)).2, fun l => (abs_le.mp (h l)).1⟩
  · rintro ⟨hu, hl⟩ l
    exact abs_le.mpr ⟨hl l, hu l⟩

theorem upper_bound_plus_nonneg_abs (f : ModLevel → ℝ) (C : ℝ)
    (hu : ∀ l, f l ≤ C) (hn : ∀ l, 0 ≤ f l) :
    UniformAbs f C := fun l => by rw [abs_of_nonneg (hn l)]; exact hu l

theorem upper_only_not_abs :
    ∃ f : ModLevel → ℝ, (∀ l, f l ≤ 0) ∧ ¬ ∃ C, UniformAbs f C := by
  refine ⟨fun l => -(l.modulus : ℝ), fun l => neg_nonpos.mpr (Nat.cast_nonneg l.modulus), ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  have hnpos : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right C 0) hn)
  have h := hC ⟨n, hnpos⟩
  dsimp at h
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at h
  exact (not_lt_of_ge h) (lt_of_le_of_lt (le_max_left C 0) hn)

-- Genuine 1/n bound gives a quantitative tail and hence convergence.
theorem inverse_bound_tail (f : ModLevel → ℝ) (C ε : ℝ)
    (_hC : 0 ≤ C) (hε : 0 < ε)
    (h : ∀ l, |f l| ≤ C / (l.modulus : ℝ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ l, N ≤ l.modulus → |f l| < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  refine ⟨n+1, by omega, ?_⟩
  intro l hl
  have hcast : (n : ℝ) < l.modulus := by exact_mod_cast (show n < l.modulus by omega)
  have hdiv : C / ε < (l.modulus : ℝ) := hn.trans hcast
  have hp : 0 < (l.modulus : ℝ) := by exact_mod_cast l.pos
  have hmul := (div_lt_iff₀ hε).mp hdiv
  exact (h l).trans_lt ((div_lt_iff₀ hp).mpr (by simpa [mul_comm] using hmul))

theorem inverse_bound_tower (f : ModLevel → ℝ) (C ε : ℝ)
    (_hC : 0 ≤ C) (hε : 0 < ε)
    (h : ∀ l, |f l| ≤ C / (l.modulus : ℝ)) :
    Tail (fun l => |f l| < ε) := by
  obtain ⟨N, hN, ht⟩ := inverse_bound_tail f C ε _hC hε h
  exact ⟨⟨N,hN⟩, ht⟩

theorem inverse_bound_composes (f g : ModLevel → ℝ) (C D : ℝ)
    (hf : ∀ l, |f l| ≤ C / (l.modulus : ℝ))
    (hg : ∀ l, |g l| ≤ D / (l.modulus : ℝ)) :
    ∀ l, |f l + g l| ≤ (C+D) / (l.modulus : ℝ) := by
  intro l
  calc
    |f l + g l| ≤ |f l| + |g l| := abs_add_le _ _
    _ ≤ C / (l.modulus : ℝ) + D / (l.modulus : ℝ) := add_le_add (hf l) (hg l)
    _ = _ := (add_div C D _).symm

end ATK.ProfiniteUniformityRepair

#print axioms ATK.ProfiniteUniformityRepair.original_uniform_vacuous
#print axioms ATK.ProfiniteUniformityRepair.minimum_level
#print axioms ATK.ProfiniteUniformityRepair.tail_implies_cofinal
#print axioms ATK.ProfiniteUniformityRepair.upward_nonempty_tail
#print axioms ATK.ProfiniteUniformityRepair.tail_iff_cofinal_of_upward
#print axioms ATK.ProfiniteUniformityRepair.upward_tail_iff_exists
#print axioms ATK.ProfiniteUniformityRepair.original_tower_convergence_false
#print axioms ATK.ProfiniteUniformityRepair.abs_bound_iff_two_sided
#print axioms ATK.ProfiniteUniformityRepair.upper_bound_plus_nonneg_abs
#print axioms ATK.ProfiniteUniformityRepair.upper_only_not_abs
#print axioms ATK.ProfiniteUniformityRepair.inverse_bound_tail
#print axioms ATK.ProfiniteUniformityRepair.inverse_bound_tower
#print axioms ATK.ProfiniteUniformityRepair.inverse_bound_composes
