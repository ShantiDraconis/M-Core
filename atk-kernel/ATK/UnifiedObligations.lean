import ATK.ConvergenceLedger
import ATK.RiemannConcrete
import ATK.NecessidadeRH
import ATK.BealCompleto
import ATK.NSPequeno
import ATK.NSExplosao

/-!
# ATK — Obrigações O1–O8 na estrutura unificada prova/refutação (21/12/2026)

Cada obrigação recebe, quando o kernel permite, **uma** estrutura com os dois ramos:

* **O1m / linha RH** (`rotaRH`): sequência `D_N`, limite `D_∞ = inf_N D_N` provado
  (`DN_tendsto_iInf`), ponto exato `0`. Ramo prova: `D_∞ = 0 → RH`; ramo refutação:
  `D_∞ ≠ 0 → ¬RH`. As duas pontes saem do **mesmo** teorema interno
  `ATK.NecessidadeRH.rh_iff_iInf_DN` (sem `grh-lean`). O que falta é decidir o valor de `D_∞`.
* **O1** (`UniformLogBound`): equivale a `D_N · log(N+2)` limitada; implica O1m.
* **O2 / Beal** (`rotaBeal`): rota Π¹ com caixas `B`; refutação = contraexemplo finito;
  `ExclusaoResidualDescida ⟺ ∀ B, Q B` via `beal_incondicional`.
* **O3 / NS** (modelo de comparação `y' = −a y + b y³`): três regimes provados — abaixo de
  `b y₀² = a` a subsolução fica limitada, **no** ponto exato a solução é estacionária, acima
  há explosão em tempo finito. É fronteira do **modelo de comparação**, não de Navier–Stokes.
* **O4–O8**: sem sequência interna com `Tendsto` no kernel; ficam com o lema que falta
  registrado em `ledgerO4` … `ledgerO8`.

Nada aqui assume RH, Beal ou qualquer outro alvo.
-/

open Filter Topology
open ATK.ConvergenceLedger ATK.Conditional.Riemann

namespace ATK.UnifiedObligations

/-! ## O1m / RH -/

/-- Rota unificada da linha RH. -/
noncomputable def rotaRH : UnifiedRoute RiemannHypothesis where
  a := DN
  L := ⨅ N, DN N
  t := 0
  conv := ATK.RiemannConcrete.DN_tendsto_iInf
  provaBridge := ATK.NecessidadeRH.rh_iff_iInf_DN.mpr
  refutacaoBridge := fun h hRH => h (ATK.NecessidadeRH.rh_iff_iInf_DN.mp hRH)

/-- Ramo prova da linha RH: `D_∞ = 0 → RH`. -/
theorem rh_lado_prova : (⨅ N, DN N) = 0 → RiemannHypothesis := rotaRH.provaBridge

/-- Ramo refutação da linha RH: `D_∞ ≠ 0 → ¬RH`. -/
theorem rh_lado_refutacao : (⨅ N, DN N) ≠ 0 → ¬ RiemannHypothesis := rotaRH.refutacaoBridge

/-- Prova e refutação juntas: `RH ⟺ D_∞ = 0`. -/
theorem rh_unificada : RiemannHypothesis ↔ (⨅ N, DN N) = 0 := rotaRH.iff_exact

/-- `¬RH ⟺ D_∞ > 0`. -/
theorem nao_rh_unificada : ¬ RiemannHypothesis ↔ 0 < ⨅ N, DN N := by
  rw [rotaRH.not_iff_exact]
  have h0 : 0 ≤ ⨅ N, DN N := Real.iInf_nonneg fun N => DN_nonneg N
  constructor
  · intro h
    exact lt_of_le_of_ne h0 (Ne.symm h)
  · intro h
    exact ne_of_gt h

/-- Ramo refutação por margem: `D_N ≥ ε > 0` para todo `N` refuta RH. -/
theorem rh_refutacao_de_margem (ε : ℝ) (hε : 0 < ε) (hgap : ∀ N, ε ≤ DN N) :
    ¬ RiemannHypothesis :=
  rotaRH.refutacao_of_gap ε hε fun N => by
    show (0 : ℝ) + ε ≤ DN N
    linarith [hgap N]

/-- Ramo prova por compressão: `D_N ≤ u N → 0` prova RH. -/
theorem rh_prova_de_cota (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) (hup : ∀ N, DN N ≤ u N) :
    RiemannHypothesis :=
  rotaRH.prova_of_squeeze u hu (fun N => DN_nonneg N) hup

/-! ## O1 (`UniformLogBound`) -/

theorem log_pos_N (N : ℕ) : 0 < Real.log ((N : ℝ) + 2) :=
  Real.log_pos (by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith)

/-- O1 ⟺ `D_N · log(N+2)` limitada superiormente. -/
theorem O1_iff_limitada :
    UniformLogBound ↔ ∃ K : ℝ, ∀ N : ℕ, DN N * Real.log ((N : ℝ) + 2) ≤ K := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K, fun N => (le_div_iff₀ (log_pos_N N)).mp (hK N)⟩
  · rintro ⟨K, hK⟩
    exact ⟨K, fun N => (le_div_iff₀ (log_pos_N N)).mpr (hK N)⟩

/-- O1 ⇒ RH (pela rota unificada, sem pontes externas). -/
theorem O1_implica_rh (h : UniformLogBound) : RiemannHypothesis :=
  ATK.NecessidadeRH.rh_iff_DN.mpr (DN_tendsto_zero h)

/-- Refutação de RH ⇒ refutação de O1. -/
theorem nao_rh_refuta_O1 (h : ¬ RiemannHypothesis) : ¬ UniformLogBound :=
  fun hO1 => h (O1_implica_rh hO1)

/-! ## O2 / Beal: rota Π¹ -/

open ATK.Conditional.Beal

/-- Caixa `B`: nenhum contraexemplo de Beal com bases e expoentes `≤ B`. -/
def bealCaixa (B : ℕ) : Prop :=
  ∀ a b c x y z : ℕ, a ≤ B → b ≤ B → c ≤ B → x ≤ B → y ≤ B → z ≤ B →
    0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    a ^ x + b ^ y = c ^ z → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

theorem bealCaixa_anti {m n : ℕ} (hmn : m ≤ n) (h : bealCaixa n) : bealCaixa m :=
  fun a b c x y z ha hb hc hx hy hz =>
    h a b c x y z (ha.trans hmn) (hb.trans hmn) (hc.trans hmn) (hx.trans hmn) (hy.trans hmn)
      (hz.trans hmn)

theorem beal_iff_caixas : BealConjecture ↔ ∀ B, bealCaixa B := by
  constructor
  · intro h B a b c x y z _ _ _ _ _ _
    exact h a b c x y z
  · intro h a b c x y z
    exact h (a + b + c + x + y + z) a b c x y z (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)

theorem beal_iff_caixasQ : BealConjectureQ ↔ ∀ B, bealCaixa B := by
  rw [beal_iff_classical]
  constructor
  · intro h B a b c x y z _ _ _ _ _ _
    exact h a b c x y z
  · intro h a b c x y z
    exact h (a + b + c + x + y + z) a b c x y z (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)

/-- Rota Π¹ de Beal. -/
def rotaBeal : PiOneRoute BealConjecture :=
  ⟨bealCaixa, bealCaixa_anti, beal_iff_caixas⟩

/-- O2 (`ExclusaoResidualDescida`) na mesma rota: `O2 ⟺ ∀ B, Q B`. -/
theorem O2_iff_caixas :
    ATK.BealFermatDescent.ExclusaoResidualDescida ↔ ∀ B, bealCaixa B :=
  ATK.BealCompleto.beal_incondicional.symm.trans beal_iff_caixas

/-- Ramo refutação de O2: uma caixa com contraexemplo. -/
theorem O2_lado_refutacao (B : ℕ) (h : ¬ bealCaixa B) :
    ¬ ATK.BealFermatDescent.ExclusaoResidualDescida :=
  fun hO2 => h (O2_iff_caixas.mp hO2 B)

/-- Ramo prova de O2: todas as caixas. -/
theorem O2_lado_prova (h : ∀ B, bealCaixa B) : ATK.BealFermatDescent.ExclusaoResidualDescida :=
  O2_iff_caixas.mpr h

/-! ## O3: fronteira do modelo de comparação `y' = −a y + b y³` -/

/-- **Ponto exato** `b y₀² = a`: a solução constante `y ≡ y₀` resolve a comparação. -/
theorem ns_ponto_exato {a b y₀ : ℝ} (hex : b * y₀ ^ 2 = a) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => y₀) (-a * y₀ + b * y₀ ^ 3) t := by
  have h : -a * y₀ + b * y₀ ^ 3 = 0 := by rw [← hex]; ring
  rw [h]
  exact hasDerivAt_const t y₀

/-- **Regime abaixo** (`b M² < a`, `y(0) < M`): toda subsolução fica limitada por `M`. -/
theorem ns_regime_abaixo {y y' : ℝ → ℝ} {a b M : ℝ} (hb : 0 ≤ b) (hM0 : 0 < M)
    (hy0 : y 0 < M) (hMa : b * M ^ 2 < a) (hderiv : ∀ t, HasDerivAt y (y' t) t)
    (hineq : ∀ t, 0 ≤ t → y' t ≤ -a * y t + b * y t ^ 3) :
    ∀ t, 0 ≤ t → y t ≤ M :=
  ATK.NSPequeno.enstrofia_limitada hb hM0 hy0 hMa hderiv hineq

/-- **Regime acima** (`b y₀² > a`): a comparação explode em tempo finito. -/
theorem ns_regime_acima {a b y₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hy₀ : 0 < y₀)
    (hbig : a < b * y₀ ^ 2) :
    ∃ T : ℝ, 0 < T ∧ ∃ y : ℝ → ℝ, y 0 = y₀ ∧
      (∀ t, t < T → HasDerivAt y (-a * y t + b * y t ^ 3) t) ∧ Tendsto y (𝓝[<] T) atTop :=
  ATK.NSExplosao.explosao_comparacao ha hb hy₀ hbig

/-! ## Registros por obrigação -/

/-- O1m: convergência provada (`D_N → D_∞`) e observada (`N ≤ 1500`). -/
def recRH : ConvergenceRecord where
  sequence := "ATK.Conditional.Riemann.DN"
  target := "Tendsto DN atTop (𝓝 0)  ⟺  RiemannHypothesis"
  verifiedUpTo := 1500
  lower := 6244124485 / 1000000000000
  upper := 6244124486 / 1000000000000
  history := ["2026-12-21 atk-kernel/numerics/dn_N1500_prec45.csv (D_1500 ≈ 0,0062441; " ++
    "decrescente, sem margem positiva observada)"]
  pointsTo := none

/-- O1: `D_N · log(N+2)` observado em `[0,0442; 0,0473]` para `100 ≤ N ≤ 1500`. -/
def recO1 : ConvergenceRecord where
  sequence := "fun N => DN N * Real.log (N + 2)"
  target := "limitada (O1_iff_limitada)"
  verifiedUpTo := 1500
  lower := 442 / 10000
  upper := 474 / 10000
  history := ["2026-12-21 dn_N1500_prec45.csv: D_1500·log(1502) ≈ 0,04567; " ++
    "perto de 2+γ−log 4π ≈ 0,04619 (observado, não provado)"]
  pointsTo := some .prova

def ledgerO1m : Ledger RiemannHypothesis := ⟨.CONVERGING, recRH⟩

def ledgerO1 : Ledger UniformLogBound := ⟨.CONVERGING, recO1⟩

def ledgerO2 : Ledger ATK.BealFermatDescent.ExclusaoResidualDescida := ⟨.OPEN_MATH, PUnit.unit⟩

/-- O3 (cota a priori de enstrofia no modelo genuíno): falta a desigualdade diferencial
`y' ≤ −a y + b y³` derivada de Navier–Stokes e a remoção de `b M² < a`. -/
def ledgerO3 (P : Prop) : Ledger P := ⟨.PROOF_REQUIRED, PUnit.unit⟩

/-- O4 (SAT ∉ P): falta cota inferior superpolinomial para uma família em NP. -/
def ledgerO4 (P : Prop) : Ledger P := ⟨.OPEN_MATH, PUnit.unit⟩

/-- O5 (Hodge, codimensão do meio): ligação L3 inexistente na Mathlib. -/
def ledgerO5 (P : Prop) : Ledger P := ⟨.PARAMETER_UNRESOLVED, PUnit.unit⟩

/-- O6/O7 (BSD posto ≥ 2 e fórmula refinada): falta o lado analítico (`L(E,s)`). -/
def ledgerO6 (P : Prop) : Ledger P := ⟨.OPEN_MATH, PUnit.unit⟩

def ledgerO7 (P : Prop) : Ledger P := ⟨.OPEN_MATH, PUnit.unit⟩

/-- O8 (Yang–Mills 4D): ligação L5 inexistente na Mathlib. -/
def ledgerO8 (P : Prop) : Ledger P := ⟨.PARAMETER_UNRESOLVED, PUnit.unit⟩

end ATK.UnifiedObligations
