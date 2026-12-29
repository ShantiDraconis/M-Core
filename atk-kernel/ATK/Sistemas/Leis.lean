import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Leis compartilhadas dos sistemas de enunciado

Cada lei é provada uma vez e instanciada nos sistemas de `ATK.Sistemas.Enunciados`. O grafo é
acíclico: este módulo só importa a Mathlib.

* **Compressão multiplicativa** `D (n+1) = (1 − a n) · D n`:
  `compressao_produto` (forma fechada `D N = D 0 · ∏ (1 − a n)`) e `compressao_anula`
  (`a n ∈ [0,1]` e `Σ a n = ∞` forçam `D N → 0`). A recíproca (`a n ∈ [0,1)`, `D 0 > 0`,
  `D N → 0` ⇒ `Σ a n = ∞`) fica como obrigação explícita `CompressaoReciproca`.
* **Anulação de defeito** `defeito_vazio_iff`: o conjunto `{x | P x ∧ ¬ Q x}` (o quociente
  `P / Q` no caso conjuntista) é vazio sse `P ⊆ Q`.
* **Defeito inteiro** `defeito_nat_zero_iff`: `|a − b| = 0` em `ℤ` sse `a = b` em `ℕ`.
* **Lacuna espectral** `lacuna s = inf (s ∖ {0})` e `lacuna_pos`.
* **Expoente de crescimento** `expoente T = limsup log T n / log n` em `EReal`; a ponte
  "expoente finito ⇔ tempo polinomial" fica como obrigação `ExpoentePolinomial`.
* **Transferência hiper-real** `tendsto_iff_hyper`, `tendsto_iff_hyper_seq`: um limite padrão
  é o mesmo que um limite hiper-real ao longo de toda reindexação `g → ∞`.
-/

open Filter Topology Finset

namespace ATK.Sistemas.Leis

/-! ## Compressão multiplicativa -/

theorem compressao_produto {D a : ℕ → ℝ} (h : ∀ n, D (n + 1) = (1 - a n) * D n) (N : ℕ) :
    D N = D 0 * ∏ n ∈ range N, (1 - a n) := by
  induction N with
  | zero => simp
  | succ N ih => rw [h, ih, prod_range_succ]; ring

theorem compressao_anula {D a : ℕ → ℝ} (h : ∀ n, D (n + 1) = (1 - a n) * D n)
    (h0 : 0 ≤ D 0) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hdiv : Tendsto (fun N => ∑ n ∈ range N, a n) atTop atTop) :
    Tendsto D atTop (𝓝 0) := by
  have hnn : ∀ N, 0 ≤ ∏ n ∈ range N, (1 - a n) :=
    fun N => prod_nonneg fun n _ => by linarith [(ha n).2]
  have hprod : ∀ N, ∏ n ∈ range N, (1 - a n) ≤ Real.exp (-(∑ n ∈ range N, a n)) := by
    intro N
    rw [← sum_neg_distrib, Real.exp_sum]
    apply prod_le_prod₀
    · intro n _
      linarith [(ha n).2]
    · intro n _
      have := Real.add_one_le_exp (-a n)
      linarith
  have hexp : Tendsto (fun N => Real.exp (-(∑ n ∈ range N, a n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  have hup : Tendsto (fun N => D 0 * Real.exp (-(∑ n ∈ range N, a n))) atTop (𝓝 0) := by
    simpa using hexp.const_mul (D 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun N => ?_) (fun N => ?_)
  · show (0 : ℝ) ≤ D N
    rw [compressao_produto h N]
    exact mul_nonneg h0 (hnn N)
  · show D N ≤ D 0 * Real.exp (-(∑ n ∈ range N, a n))
    rw [compressao_produto h N]
    exact mul_le_mul_of_nonneg_left (hprod N) h0

/-- Obrigação explícita (recíproca da compressão): ainda sem prova no núcleo. -/
def CompressaoReciproca : Prop :=
  ∀ D a : ℕ → ℝ, (∀ n, D (n + 1) = (1 - a n) * D n) → 0 < D 0 → (∀ n, 0 ≤ a n ∧ a n < 1) →
    Tendsto D atTop (𝓝 0) → Tendsto (fun N => ∑ n ∈ range N, a n) atTop atTop

/-! ## Anulação de defeito -/

theorem defeito_vazio_iff {α : Type*} (P Q : α → Prop) :
    {x | P x ∧ ¬ Q x} = ∅ ↔ ∀ x, P x → Q x := by
  constructor
  · intro h x hP
    by_contra hQ
    have hx : x ∈ {x | P x ∧ ¬ Q x} := ⟨hP, hQ⟩
    rw [h] at hx
    exact hx
  · intro h
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact h x

theorem defeito_nat_zero_iff (a b : ℕ) : ((a : ℤ) - b).natAbs = 0 ↔ a = b := by
  rw [Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj]

/-! ## Lacuna espectral -/

/-- `inf (s ∖ {0})`: a lacuna acima do vácuo. -/
noncomputable def lacuna (s : Set ℝ) : ℝ := sInf (s \ {0})

theorem lacuna_pos {s : Set ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hne : (s \ {0}).Nonempty)
    (h : ∀ x ∈ s \ {0}, Δ ≤ x) : 0 < lacuna s :=
  lt_of_lt_of_le hΔ (le_csInf hne h)

/-! ## Expoente de crescimento -/

/-- `Γ(T) = limsup log T(n) / log n`, em `EReal` (pode valer `⊤`). -/
noncomputable def expoente (T : ℕ → ℝ) : EReal :=
  limsup (fun n : ℕ => ((Real.log (T n) / Real.log n : ℝ) : EReal)) atTop

/-- Obrigação explícita: expoente finito ⇔ cota polinomial (para `T ≥ 1`). -/
def ExpoentePolinomial : Prop :=
  ∀ T : ℕ → ℝ, (∀ n, 1 ≤ T n) →
    (expoente T < ⊤ ↔ ∃ k : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, T n ≤ C * (n : ℝ) ^ k)

/-! ## Transferência hiper-real -/

/-- Infinitesimal: parte padrão 0. -/
def Infinitesimal (x : ℝ*) : Prop := x.Tendsto (𝓝 0)

/-- Infinito positivo: maior que todo real. -/
def InfinitoPositivo (x : ℝ*) : Prop := x.Tendsto atTop

theorem tendsto_iff_hyper {u : ℕ → ℝ} {l : Filter ℝ} :
    Tendsto u atTop l ↔
      ∀ g : ℕ → ℕ, Tendsto g atTop atTop → (Hyperreal.ofSeq (u ∘ g)).Tendsto l := by
  constructor
  · intro hu g hg
    rw [Hyperreal.tendsto_ofSeq]
    exact (hu.comp hg).mono_left (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  · intro h
    by_contra hne
    rw [Filter.tendsto_def] at hne
    push_neg at hne
    obtain ⟨s, hs, hns⟩ := hne
    have hfreq : ∃ᶠ n in atTop, ¬ (u n ∈ s) := Filter.not_eventually.mp hns
    obtain ⟨φ, hφ, hφs⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hφl := h φ hφ.tendsto_atTop
    rw [Hyperreal.tendsto_ofSeq] at hφl
    have hev : (u ∘ φ) ⁻¹' s ∈ (Filter.hyperfilter ℕ : Filter ℕ) := hφl hs
    have hvazio : (u ∘ φ) ⁻¹' s = ∅ := by
      ext n
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_empty_iff_false, iff_false]
      exact hφs n
    rw [hvazio] at hev
    exact Filter.empty_notMem _ hev

theorem tendsto_iff_hyper_seq {α : Type*} {k : Filter α} [k.IsCountablyGenerated]
    {f : α → ℝ} {l : Filter ℝ} :
    Tendsto f k l ↔
      ∀ x : ℕ → α, Tendsto x atTop k → (Hyperreal.ofSeq (f ∘ x)).Tendsto l := by
  constructor
  · intro hf x hx
    rw [Hyperreal.tendsto_ofSeq]
    exact (hf.comp hx).mono_left (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  · intro h
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    exact tendsto_iff_hyper.2 fun g hg => h (x ∘ g) (hx.comp hg)

end ATK.Sistemas.Leis

#print axioms ATK.Sistemas.Leis.compressao_produto
#print axioms ATK.Sistemas.Leis.compressao_anula
#print axioms ATK.Sistemas.Leis.defeito_vazio_iff
#print axioms ATK.Sistemas.Leis.defeito_nat_zero_iff
#print axioms ATK.Sistemas.Leis.lacuna_pos
#print axioms ATK.Sistemas.Leis.tendsto_iff_hyper
#print axioms ATK.Sistemas.Leis.tendsto_iff_hyper_seq
