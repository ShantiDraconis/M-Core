import ATK.XiTP
import ATK.XiCrescimento
import ATK.FinalCertificate
import ATK.Conditional.NavierStokes

/-!
# ATK — Cadeias de elos das obrigações e testemunhas terminais (21/12/2026)

Para cada linha, a cadeia vai do que o kernel já aceitou até o enunciado terminal. Cada elo é:

* um **teorema** (aceito pelo kernel), ou
* uma **definição `Prop`** com o enunciado exato do elo que falta (`PROOF_REQUIRED` etc.).
  Nenhum elo aberto é axioma: ele só aparece como **hipótese** dos teoremas de cadeia.

As testemunhas terminais (`testemunhaFinalRoot`, `testemunhaFinalRootMath`) são funções explícitas
dos elos abertos: o tipo é checado agora e a testemunha se monta sozinha quando cada elo fechar.
As testemunhas parciais que existem de fato estão construídas: `parcialCaixas` aqui e
`ATK.Coexistence.finalRootMathParcial` (linhas RH e Beal de `FINAL_ROOT_MATH`).

Nada aqui usa `grh-lean`. `ATK.HerancaRH.herdado_toeplitz_tn` (que importa a prova externa) não
é usado: pela regra do titular, prova externa não fecha linha.
-/

open Filter Topology
open ATK.ConvergenceLedger ATK.UnifiedObligations
open ATK.Conditional.Riemann
open ATK.ToeplitzTN (toep)

namespace ATK.ObligationChains

/-! ## RH: rota de Toeplitz (Pólya–Schur / Edrei) -/

/-- **Elo aberto RH.1 (lado prova, PROOF_REQUIRED)**: positividade total da matriz de Toeplitz
dos coeficientes `aₙ` de `Ξ`. -/
def RH_TN : Prop := (toep ATK.XiTP.aXi).IsTotallyNonneg

/-- **Elo aberto RH.2 (ponte para o lado refutação, PROOF_REQUIRED)**: RH ⇒ TN. Precisa do
teorema de Edrei para séries inteiras e da fatoração de Hadamard de `Ξ` (genus 0 em `w = −t²`). -/
def RH_Edrei : Prop := RiemannHypothesis → RH_TN

/-- Kernel: TN ⇒ RH (`ATK.XiTP.rh_de_tn`). -/
theorem rh_de_tn : RH_TN → RiemannHypothesis := ATK.XiTP.rh_de_tn

/-- Com a ponte RH.2, prova e refutação de RH ficam na mesma matriz: `RH ⟺ TN`. -/
theorem rh_iff_tn (hE : RH_Edrei) : RiemannHypothesis ↔ RH_TN := ⟨hE, rh_de_tn⟩

/-- **Elo RH.2 fechado** (22/12/2026): `RH → TN` é `ATK.XiCresc.tn_de_rh` (Hadamard de gênero 0
com a cota de crescimento `|B(w)| ≤ 320·exp(320|w|^{3/4})`). -/
theorem rh_edrei : RH_Edrei := ATK.XiCresc.tn_de_rh

/-- `RH ⟺ TN` sem hipótese. -/
theorem rh_iff_tn_incond : RiemannHypothesis ↔ RH_TN := rh_iff_tn rh_edrei

/-- Lado refutação: com a ponte RH.2, um menor negativo refuta RH. -/
theorem nao_rh_de_menor (hE : RH_Edrei) {r : ℕ} {I J : Fin r → ℕ} (hI : StrictMono I)
    (hJ : StrictMono J) (hneg : ((toep ATK.XiTP.aXi).submatrix I J).det < 0) :
    ¬ RiemannHypothesis :=
  fun hRH => absurd (hE hRH hI hJ) (not_le.mpr hneg)

/-- Janela `n` dos coeficientes: `(a,b,c,d,e) = (aₙ,…,aₙ₊₄)`. -/
noncomputable def janela (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ATK.XiTP.aXi (n + 2), ATK.XiTP.aXi (n + 1), ATK.XiTP.aXi n;
     ATK.XiTP.aXi (n + 3), ATK.XiTP.aXi (n + 2), ATK.XiTP.aXi (n + 1);
     ATK.XiTP.aXi (n + 4), ATK.XiTP.aXi (n + 3), ATK.XiTP.aXi (n + 2)]

theorem janela_eq_submatrix (n : ℕ) :
    janela n = (toep ATK.XiTP.aXi).submatrix ![n + 2, n + 3, n + 4] ![0, 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [janela, toep]

theorem sm_rows (n : ℕ) : StrictMono (![n + 2, n + 3, n + 4] : Fin 3 → ℕ) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all <;> omega

theorem sm_cols : StrictMono (![0, 1, 2] : Fin 3 → ℕ) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all <;> omega

/-- Kernel: TN ⇒ cada menor contíguo 3×3 (janela `n`) é `≥ 0`. -/
theorem tn_janela (h : RH_TN) (n : ℕ) : 0 ≤ (janela n).det := by
  rw [janela_eq_submatrix]; exact h (sm_rows n) sm_cols

/-- Kernel: TN ⇒ condensação `cD₃ ≥ 0` em toda janela (com `c = aₙ₊₂ > 0`). -/
theorem tn_cd3 (h : RH_TN) (n : ℕ) (hc : 0 < ATK.XiTP.aXi (n + 2)) :
    (ATK.XiTP.aXi (n + 1) ^ 2 - ATK.XiTP.aXi n * ATK.XiTP.aXi (n + 2)) *
        (ATK.XiTP.aXi (n + 3) ^ 2 - ATK.XiTP.aXi (n + 2) * ATK.XiTP.aXi (n + 4)) ≤
      (ATK.XiTP.aXi (n + 2) ^ 2 - ATK.XiTP.aXi (n + 1) * ATK.XiTP.aXi (n + 3)) ^ 2 :=
  (ATK.XiTP.toeplitz_three_condensation_iff _ _ _ _ _ hc).mp (tn_janela h n)

/-- **Elo aberto RH.3 (PROOF_REQUIRED)**: `cD₃ ≥ 0` em toda janela. Necessário para RH.1
(`tn_cd3`), não suficiente. Observado nas janelas 0–40. -/
def RH_CD3 : Prop := ∀ n, 0 ≤ (janela n).det

/-- Lado refutação da janela: com a ponte RH.2, uma janela negativa refuta RH. -/
theorem nao_rh_de_janela (hE : RH_Edrei) (n : ℕ) (h : (janela n).det < 0) : ¬ RiemannHypothesis := by
  rw [janela_eq_submatrix] at h
  exact nao_rh_de_menor hE (sm_rows n) sm_cols h

/-- Um menor de Toeplitz negativo dos `aₙ` refuta RH, sem hipótese (RH.2 fechado). -/
theorem nao_rh_de_menor_incond {r : ℕ} {I J : Fin r → ℕ} (hI : StrictMono I)
    (hJ : StrictMono J) (hneg : ((toep ATK.XiTP.aXi).submatrix I J).det < 0) :
    ¬ RiemannHypothesis :=
  nao_rh_de_menor rh_edrei hI hJ hneg

/-- Uma janela `3×3` negativa refuta RH, sem hipótese. -/
theorem nao_rh_de_janela_incond (n : ℕ) (h : (janela n).det < 0) : ¬ RiemannHypothesis :=
  nao_rh_de_janela rh_edrei n h

/-! ## RH: rota de Báez-Duarte (já unificada) e conflito com O1 -/

/-- **Elo aberto RH.4 (PROOF_REQUIRED)**: `D_∞ = 0`. -/
def RH_DInf : Prop := (⨅ N, DN N) = 0

theorem rh_de_dinf : RH_DInf → RiemannHypothesis := rh_unificada.mpr

/-- As duas rotas da linha RH se cruzam: `D_∞ = 0 ⟺ RH ⟸ TN`, e com RH.2 `D_∞ = 0 ⟺ TN`. -/
theorem dinf_iff_tn (hE : RH_Edrei) : RH_DInf ↔ RH_TN :=
  rh_unificada.symm.trans (rh_iff_tn hE)

/-! ## Beal: rota Π¹ -/

/-- **Elo aberto Beal.1 (PROOF_REQUIRED)**: todas as caixas. -/
def Beal_Caixas : Prop := ∀ B, bealCaixa B

theorem beal_de_caixas : Beal_Caixas → ATK.Conditional.Beal.BealConjecture := beal_iff_caixas.mpr

/-- Forma decidível de uma caixa (quantificadores em `Finset.range`; primo comum via `mdc ≠ 1`). -/
def caixaDec (B : ℕ) : Prop :=
  ∀ a ∈ Finset.range (B + 1), ∀ b ∈ Finset.range (B + 1), ∀ c ∈ Finset.range (B + 1),
  ∀ x ∈ Finset.range (B + 1), ∀ y ∈ Finset.range (B + 1), ∀ z ∈ Finset.range (B + 1),
    0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    a ^ x + b ^ y = c ^ z → Nat.gcd (Nat.gcd a b) c ≠ 1

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
instance (B : ℕ) : Decidable (caixaDec B) := by unfold caixaDec; infer_instance

theorem caixa_de_dec {B : ℕ} (h : caixaDec B) : bealCaixa B := by
  intro a b c x y z ha hb hc hx hy hz a0 b0 c0 x2 y2 z2 he
  obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd <| h a (Finset.mem_range.mpr (by omega)) b (Finset.mem_range.mpr (by omega))
    c (Finset.mem_range.mpr (by omega)) x (Finset.mem_range.mpr (by omega))
    y (Finset.mem_range.mpr (by omega)) z (Finset.mem_range.mpr (by omega)) a0 b0 c0 x2 y2 z2 he
  exact ⟨p, hp.1, hp.2.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)),
    hp.2.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)), hp.2.trans (Nat.gcd_dvd_right _ _)⟩

/-- **Testemunha parcial verificada pelo kernel**: a caixa `B = 4` não tem contraexemplo. -/
theorem caixa4 : bealCaixa 4 := caixa_de_dec (by decide +kernel)

/-! ## NS: modelo de comparação -/

/-- **Elo aberto NS.1 (PROOF_REQUIRED)**: a desigualdade diferencial da enstrofia no modelo
genuíno, com constantes `a, b > 0` que dependem só de `ν` (e do domínio). -/
def NS_Desigualdade (M : ATK.Conditional.NavierStokes.NSModel) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ d, M.Admissible d → ∃ y' : ℝ → ℝ,
    (∀ t, HasDerivAt (M.enstrophy d) (y' t) t) ∧
      ∀ t, 0 ≤ t → y' t ≤ -a * M.enstrophy d t + b * M.enstrophy d t ^ 3

/-- Kernel: com NS.1, dado pequeno (`b·M² < a`) ⇒ enstrofia limitada. O resíduo (dados grandes) é
exatamente onde a comparação explode (`ns_regime_acima`): NS.1 sozinho não fecha O3. -/
theorem ns_dado_pequeno {M : ATK.Conditional.NavierStokes.NSModel} {a b K : ℝ} (hb : 0 ≤ b)
    (hK : 0 < K) (hKa : b * K ^ 2 < a) {d} {y' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt (M.enstrophy d) (y' t) t)
    (hi : ∀ t, 0 ≤ t → y' t ≤ -a * M.enstrophy d t + b * M.enstrophy d t ^ 3)
    (h0 : M.enstrophy d 0 < K) : ∀ t, 0 ≤ t → M.enstrophy d t ≤ K :=
  ns_regime_abaixo hb hK h0 hKa hd hi

/-! ## Testemunhas terminais como funções dos elos -/

/-- **Testemunha final clássica**: com as sete linhas fechadas pelo lado `prova`, monta
`w : FINAL_ROOT` e `w₇`. RH entra pelo elo RH.1 (ou RH.4), Beal pelo elo Beal.1; NS, P vs NP,
Hodge, BSD e YM entram como os enunciados dos seus portões. -/
def testemunhaFinalRoot {ns pnp hodge bsd ym : Prop} (rh1 : RH_TN) (beal1 : Beal_Caixas)
    (hns : ns) (hpnp : pnp) (hhodge : hodge) (hbsd : bsd) (hym : ym) :
    ATK.FinalCertificate.CertificadoFinal ns pnp hodge bsd ym where
  side := fun _ => .prova
  closed := fun i => by
    fin_cases i
    · exact rh_de_tn rh1
    · exact beal_de_caixas beal1
    · exact hns
    · exact hpnp
    · exact hhodge
    · exact hbsd
    · exact hym

/-- **Testemunha parcial de Beal**: a caixa 4 (construída, sem hipótese). -/
theorem parcialCaixas : bealCaixa 4 := caixa4

/-- Estado dos elos abertos (lista lida pelo script do grafo). -/
def elosAbertos : List (String × String) :=
  [("RH.1 RH_TN", "PROOF_REQUIRED"), ("RH.2 RH_Edrei", "VERIFIED"),
   ("RH.3 RH_CD3", "PROOF_REQUIRED"), ("RH.4 RH_DInf", "PROOF_REQUIRED"),
   ("Beal.1 Beal_Caixas", "PROOF_REQUIRED"), ("NS.1 NS_Desigualdade", "PROOF_REQUIRED"),
   ("NS.2 dados grandes (O3)", "OPEN_MATH"), ("PNP.1 SATNotInP modeloPNP SAT", "OPEN_MATH"),
   ("Hodge.0 modelo L3", "PARAMETER_UNRESOLVED"), ("YM.0 modelo L5", "PARAMETER_UNRESOLVED"),
   ("BSD.1 RankOpen / RefinedOpen", "OPEN_MATH")]

end ATK.ObligationChains

#print axioms ATK.ObligationChains.rh_iff_tn
#print axioms ATK.ObligationChains.rh_edrei
#print axioms ATK.ObligationChains.rh_iff_tn_incond
#print axioms ATK.ObligationChains.nao_rh_de_menor
#print axioms ATK.ObligationChains.tn_janela
#print axioms ATK.ObligationChains.tn_cd3
#print axioms ATK.ObligationChains.nao_rh_de_janela
#print axioms ATK.ObligationChains.nao_rh_de_menor_incond
#print axioms ATK.ObligationChains.nao_rh_de_janela_incond
#print axioms ATK.ObligationChains.dinf_iff_tn
#print axioms ATK.ObligationChains.caixa4
#print axioms ATK.ObligationChains.ns_dado_pequeno
#print axioms ATK.ObligationChains.testemunhaFinalRoot
