import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology Set
namespace ATKNulos

inductive Mark where
  | pure | pos | neg | deg | pi
deriving DecidableEq, Repr


def classe : Mark → Filter ℝ
  | .pure => ⊥
  | .pos => 𝓝[>] 0
  | .neg => 𝓝[<] 0
  | .deg => 𝓝[≠] 0
  | .pi => ⊤

theorem mais_le_furado : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ h => ne_of_gt h
theorem menos_le_furado : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ h => ne_of_lt h


def prodMarca (a b : Mark) : Mark :=
  if a = .pure ∨ b = .pure then .pure
  else if a = .pi ∨ b = .pi then .pi
  else if a = .deg ∨ b = .deg then .deg
  else if a = b then .pos else .neg

theorem prodMarca_comm (a b : Mark) : prodMarca a b = prodMarca b a := by
  cases a <;> cases b <;> rfl
theorem prodMarca_assoc (a b c : Mark) :
    prodMarca (prodMarca a b) c = prodMarca a (prodMarca b c) := by
  cases a <;> cases b <;> cases c <;> rfl

section Produtos
variable {α : Type*} {l : Filter α} {f g : α → ℝ}

theorem prod_pos_pos (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[>] 0)) :
    Tendsto (fun x => f x * g x) l (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact mul_pos (mem_Ioi.mp h1) (mem_Ioi.mp h2)

theorem prod_pos_neg (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[<] 0)) :
    Tendsto (fun x => f x * g x) l (𝓝[<] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact mul_neg_of_pos_of_neg (mem_Ioi.mp h1) (mem_Iio.mp h2)

theorem prod_neg_pos (hf : Tendsto f l (𝓝[<] 0)) (hg : Tendsto g l (𝓝[>] 0)) :
    Tendsto (fun x => f x * g x) l (𝓝[<] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact mul_neg_of_neg_of_pos (mem_Iio.mp h1) (mem_Ioi.mp h2)

theorem prod_neg_neg (hf : Tendsto f l (𝓝[<] 0)) (hg : Tendsto g l (𝓝[<] 0)) :
    Tendsto (fun x => f x * g x) l (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact mul_pos_of_neg_of_neg (mem_Iio.mp h1) (mem_Iio.mp h2)

theorem prod_furado (hf : Tendsto f l (𝓝[≠] 0)) (hg : Tendsto g l (𝓝[≠] 0)) :
    Tendsto (fun x => f x * g x) l (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact mul_ne_zero h1 h2

/-- A soma de `NULL^+` com `NULL^-` so garante tender a zero. -/
theorem soma_pos_neg (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[<] 0)) :
    Tendsto (fun x => f x + g x) l (𝓝 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg
  simpa using hf.1.add hg.1

theorem soma_pos_pos (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[>] 0)) :
    Tendsto (fun x => f x + g x) l (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.add hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact add_pos (mem_Ioi.mp h1) (mem_Ioi.mp h2)

end Produtos

/-- **A tabela de produto e correta** nas 25 combinacoes de marcas. -/
theorem produto_correto (a b : Mark) :
    Tendsto (fun p : ℝ × ℝ => p.1 * p.2) (classe a ×ˢ classe b) (classe (prodMarca a b)) := by
  cases a <;> cases b <;>
    first
    | (simp only [classe, Filter.bot_prod, Filter.prod_bot]; exact tendsto_bot)
    | exact tendsto_top
    | exact prod_pos_pos tendsto_fst tendsto_snd
    | exact prod_pos_neg tendsto_fst tendsto_snd
    | exact prod_neg_pos tendsto_fst tendsto_snd
    | exact prod_neg_neg tendsto_fst tendsto_snd
    | exact prod_furado tendsto_fst tendsto_snd
    | exact prod_furado tendsto_fst (tendsto_snd.mono_right mais_le_furado)
    | exact prod_furado tendsto_fst (tendsto_snd.mono_right menos_le_furado)
    | exact prod_furado (tendsto_fst.mono_right mais_le_furado) tendsto_snd
    | exact prod_furado (tendsto_fst.mono_right menos_le_furado) tendsto_snd



/-- The hypotheses in the original product consumers are exactly ordinary
convergence to zero plus eventual membership in the oriented half-line. -/
theorem pos_iff {α : Type*} {l : Filter α} {f : α → ℝ} :
    Tendsto f l (𝓝[>] 0) ↔ Tendsto f l (𝓝 0) ∧ ∀ᶠ x in l, 0 < f x :=
  tendsto_nhdsWithin_iff

theorem neg_iff {α : Type*} {l : Filter α} {f : α → ℝ} :
    Tendsto f l (𝓝[<] 0) ↔ Tendsto f l (𝓝 0) ∧ ∀ᶠ x in l, f x < 0 :=
  tendsto_nhdsWithin_iff

theorem punctured_iff {α : Type*} {l : Filter α} {f : α → ℝ} :
    Tendsto f l (𝓝[≠] 0) ↔ Tendsto f l (𝓝 0) ∧ ∀ᶠ x in l, f x ≠ 0 :=
  tendsto_nhdsWithin_iff

theorem sum_pos_neg_pos_iff {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[<] 0)) :
    Tendsto (fun x => f x + g x) l (𝓝[>] 0) ↔ ∀ᶠ x in l, -g x < f x := by
  rw [pos_iff]
  refine ⟨fun h => ?_, fun h => ⟨soma_pos_neg hf hg, ?_⟩⟩
  · filter_upwards [h.2] with x hx
    linarith
  · filter_upwards [h] with x hx
    linarith

theorem sum_pos_neg_neg_iff {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[<] 0)) :
    Tendsto (fun x => f x + g x) l (𝓝[<] 0) ↔ ∀ᶠ x in l, f x < -g x := by
  rw [neg_iff]
  refine ⟨fun h => ?_, fun h => ⟨soma_pos_neg hf hg, ?_⟩⟩
  · filter_upwards [h.2] with x hx
    linarith
  · filter_upwards [h] with x hx
    linarith

theorem sum_pos_neg_punctured_iff {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[<] 0)) :
    Tendsto (fun x => f x + g x) l (𝓝[≠] 0) ↔ ∀ᶠ x in l, f x ≠ -g x := by
  rw [punctured_iff]
  refine ⟨fun h => ?_, fun h => ⟨soma_pos_neg hf hg, ?_⟩⟩
  · filter_upwards [h.2] with x hx
    intro he
    apply hx
    linarith
  · filter_upwards [h] with x hx
    intro he
    apply hx
    linarith

end ATKNulos

#print axioms ATKNulos.prod_pos_pos
#print axioms ATKNulos.prod_pos_neg
#print axioms ATKNulos.prod_neg_pos
#print axioms ATKNulos.prod_neg_neg
#print axioms ATKNulos.prod_furado
#print axioms ATKNulos.soma_pos_neg
#print axioms ATKNulos.soma_pos_pos
#print axioms ATKNulos.produto_correto
#print axioms ATKNulos.pos_iff
#print axioms ATKNulos.neg_iff
#print axioms ATKNulos.punctured_iff
#print axioms ATKNulos.sum_pos_neg_pos_iff
#print axioms ATKNulos.sum_pos_neg_neg_iff
#print axioms ATKNulos.sum_pos_neg_punctured_iff

