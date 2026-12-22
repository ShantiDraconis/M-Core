/-
  Biblioteca de nulos: relacoes entre os modos de zero. NAO COMPILADO.
  Classe: ferramenta (fatos conhecidos da Mathlib).
-/
import Mathlib

open Filter Topology Set

namespace BibliotecaNulos

theorem exato_le : (pure 0 : Filter ℝ) ≤ 𝓝 0 := pure_le_nhds 0

theorem mais_menos_disjuntos : Disjoint (𝓝[<] (0 : ℝ)) (𝓝[>] 0) :=
  Filter.disjoint_of_disjoint_of_mem
    (Set.disjoint_left.2 fun _ (h1 : _ < (0 : ℝ)) (h2 : (0 : ℝ) < _) => lt_asymm h1 h2)
    self_mem_nhdsWithin self_mem_nhdsWithin

theorem furado_eq : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
  rw [← nhdsWithin_union, Set.Iio_union_Ioi]

/-- `0/0` realiza qualquer limite: nao existe um valor unico compativel com todos. -/
theorem zero_sobre_zero_realiza_todo_L (L : ℝ) :
    Tendsto (fun x : ℝ => L * x / x) (𝓝[≠] 0) (𝓝 L) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (mul_div_cancel_right₀ L hx).symm

theorem lixo_div (a : ℝ) : a / 0 = 0 := div_zero a
theorem lixo_log : Real.log 0 = 0 := Real.log_zero
theorem lixo_sqrt : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
theorem lixo_sinf : sInf (∅ : Set ℝ) = 0 := Real.sInf_empty
theorem lixo_natsub : (2 : ℕ) - 3 = 0 := rfl
theorem lixo_integral {f : ℝ → ℝ} (h : ¬ MeasureTheory.Integrable f) : ∫ x, f x = 0 :=
  MeasureTheory.integral_undef h

end BibliotecaNulos
