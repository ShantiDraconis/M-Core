import ATK.ProdutorO1
import ATK.ContracaoDN
import ATK.ZeroClasses.LiUm

/-!
# Produtor O1: o piso `C₀ = 2 + γ − log 4π` para `Q_N` e a não monotonia de `Q_N`

`Q_N = D_N log(N + 2)` (`ATK.ProdutorO1.Q`). Dois fatos:

* **Sem RH, `Q_N → ∞`** (`Q_tende_infinito_de_naoRH`, incondicional): `inf_N D_N > 0` (ponte de
  Báez-Duarte, `BaezDuarteBridge.riemann_of_iInf_zero`) e `log(N + 2) → ∞`.
* **Com RH**, o piso de Burnol (2002) dá `liminf D_N log N ≥ Σ_ρ m(ρ)²/|ρ|²`. Esse teorema publicado
  não está formalizado: entra como a hipótese nomeada `PisoBurnol`, na forma mais fraca com
  multiplicidade (`Σ_{(ρ,j)} 1/|ρ|²`, já que `m² ≥ m`). Com `LiUm.soma_inv_quad_ge`
  (`Σ 1/|ρ|² ≥ C₀`, no kernel) sai

  **`PisoBurnol ⟹ ∀ ε > 0, Q_N ≥ C₀ − ε` a partir de algum `N`**   (`piso_Q`),

  nos dois casos (RH ou não).

Consequência para a leitura dos números: **se `Q_{N₀} < C₀` para algum `N₀`, então `Q` não é
decrescente em `[N₀, ∞)`** (`nao_antitona_de`). Com o certificado intervalar de `D₂₅₆`
(`ProdutorO1.CertD256`), `Q₂₅₆ < 0,04619 < C₀` (`Q_256_lt_C0`), logo **`Q` não é decrescente em
`[256, ∞)`** (`nao_antitona_256`). A queda de `Q_N` vista nos dados (de `0,0457` em `N = 256` a
`0,0442` em `N = 695`, `numerics/produtores_O1.py`) tem de se inverter.

Nada aqui prova O1 nem RH. Classificação: **consequência** (condicional a `PisoBurnol` e a
`CertD256`, ambos externos e nomeados).
-/

open Real Set Filter Topology

namespace ATK.ProdutorO1Burnol

open ATK.Conditional.Riemann (DN DN_nonneg)
open ATK.ProdutorO1 (Q log_pos_N log_two_lt CertD256)
open ATK.ZeroClasses.Canonico (ZM)
open ATK.ZeroClasses.LagariasHadamard (rZ)

/-- `C₀ = 2 + γ − log 4π = Σ_ρ 1/(ρ(1 − ρ))`. -/
noncomputable def C0 : ℝ := 2 + eulerMascheroniConstant - Real.log (4 * π)

theorem C0_gt : (4619 / 10 ^ 5 : ℝ) < C0 := ATK.GamaCotas.C0_cotas.1

/-- **Sem RH, `Q_N → ∞`** (incondicional). -/
theorem Q_tende_infinito_de_naoRH (h : ¬ RiemannHypothesis) : Tendsto Q atTop atTop := by
  have hd : 0 < ⨅ N, DN N := by
    rcases ATK.ContracaoDN.Dinf_nonneg.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (ATK.BaezDuarteBridge.riemann_of_iInf_zero heq.symm) h
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono (fun N => ?_) (hlog.const_mul_atTop hd)
  exact mul_le_mul_of_nonneg_right (ciInf_le ATK.ContracaoDN.bdd_DN N) (log_pos_N N).le

/-- **Piso de Burnol** (J.-F. Burnol, *A lower bound in an approximation problem involving the zeros
of the Riemann zeta function*, Adv. Math. 170 (2002), Teorema 1.3; na forma de Bettin–Conrey–Farmer,
arXiv:1211.5191, §1): sob RH, `liminf_N D_N log N ≥ Σ_ρ m(ρ)²/|ρ|²`. Aqui na forma mais fraca com
multiplicidade (`m² ≥ m`). **Teorema publicado, não formalizado: hipótese nomeada.** -/
def PisoBurnol : Prop :=
  RiemannHypothesis → ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
    (∑' q : ZM, 1 / ‖rZ q‖ ^ 2) - ε ≤ DN N * Real.log N

/-- **`PisoBurnol ⟹ Q_N ≥ C₀ − ε` a partir de algum `N`**, com ou sem RH. -/
theorem piso_Q (hB : PisoBurnol) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, C0 - ε ≤ Q N := by
  by_cases hRH : RiemannHypothesis
  · filter_upwards [hB hRH ε hε, eventually_ge_atTop 1] with N hN hN1
    have hS := ATK.ZeroClasses.LiUm.soma_inv_quad_ge
    have hNpos : (0 : ℝ) < N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      linarith
    have hlog : Real.log N ≤ Real.log ((N : ℝ) + 2) := Real.log_le_log hNpos (by linarith)
    have hm := mul_le_mul_of_nonneg_left hlog (DN_nonneg N)
    have hQ : Q N = DN N * Real.log ((N : ℝ) + 2) := rfl
    unfold C0
    linarith
  · exact (Q_tende_infinito_de_naoRH hRH).eventually_ge_atTop (C0 - ε)

/-- **Se `Q_{N₀} < C₀`, `Q` não é decrescente em `[N₀, ∞)`** (sob `PisoBurnol`). -/
theorem nao_antitona_de (hB : PisoBurnol) {N₀ : ℕ} (h : Q N₀ < C0) : ¬ AntitoneOn Q (Ici N₀) := by
  intro hA
  have hε : 0 < (C0 - Q N₀) / 2 := by linarith
  obtain ⟨N, h1, h2⟩ := ((piso_Q hB hε).and (eventually_ge_atTop N₀)).exists
  have h3 : Q N ≤ Q N₀ := hA (mem_Ici.2 le_rfl) (mem_Ici.2 h2) h2
  linarith

/-- `log 258 ≤ 8 log 2 + 1/128`. -/
theorem log_258_le : Real.log 258 ≤ 8 * Real.log 2 + 1 / 128 := by
  have hm := Real.log_mul (x := 256) (y := 258 / 256) (by norm_num) (by norm_num)
  have e : (256 : ℝ) * (258 / 256) = 258 := by norm_num
  rw [e] at hm
  have hp : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have hq : Real.log (258 / 256) ≤ 258 / 256 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

/-- **`Q₂₅₆ < C₀`** sob o certificado de `D₂₅₆`: `Q₂₅₆ ≤ 0,00823372·(8 log 2 + 1/128) < 0,04619`. -/
theorem Q_256_lt_C0 (h256 : CertD256) : Q 256 < C0 := by
  have e : Q 256 = DN 256 * Real.log 258 := by
    unfold Q
    congr 1
    norm_num
  rw [e]
  have hl0 : 0 ≤ Real.log 258 := Real.log_nonneg (by norm_num)
  have h1 : DN 256 * Real.log 258 ≤ 823372 / 10 ^ 8 * Real.log 258 :=
    mul_le_mul_of_nonneg_right h256 hl0
  have h2 := log_258_le
  have h3 := log_two_lt
  have h4 := C0_gt
  linarith

/-- **`Q` não é decrescente em `[256, ∞)`** (sob `PisoBurnol` e `CertD256`). -/
theorem nao_antitona_256 (hB : PisoBurnol) (h256 : CertD256) : ¬ AntitoneOn Q (Ici 256) :=
  nao_antitona_de hB (Q_256_lt_C0 h256)

end ATK.ProdutorO1Burnol

#print axioms ATK.ProdutorO1Burnol.Q_tende_infinito_de_naoRH
#print axioms ATK.ProdutorO1Burnol.piso_Q
#print axioms ATK.ProdutorO1Burnol.nao_antitona_de
#print axioms ATK.ProdutorO1Burnol.Q_256_lt_C0
#print axioms ATK.ProdutorO1Burnol.nao_antitona_256
