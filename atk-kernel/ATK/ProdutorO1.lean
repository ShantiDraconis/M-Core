import ATK.GramDois
import ATK.GamaCotas
import ATK.RiemannConcrete
import ATK.D3Exact.FinalCertificate

/-!
# Produtor O1 (`UniformLogBound`): a constante mínima e o máximo de `Q_N = D_N log(N + 2)`

O1 diz `∃ K, ∀ N, D_N ≤ K/log(N + 2)`, isto é, `sup_N Q_N < ∞` com `Q_N = D_N log(N + 2)`
(`uniformLogBound_iff`). Este arquivo mede a constante de O1 com o que o kernel já certifica
(`D₁`, `D₂`, `log 2`, `log 3`):

* **`Q_um_gt`**: `Q₁ = D₁ log 3 > 0,9428`. Logo toda constante de O1 tem **`K > 0,9428`** (`K_gt`), e
  **O1 com `K ≤ 0,9428` é falsa** (`O1_falha`; o contraexemplo é `N = 1`).
* **`Q_le_Q_um_ate_23`**: para `N ≤ 23`, `Q_N ≤ Q₁` (com `D_N ≤ D₂ < 0,29` e `log 25 < 3,2198`).
  `isGreatest_ate_23`: na janela `N ≤ 23` a constante ótima de O1 é exatamente `D₁ log 3`.
* **`Q_le_Q_um_cert`** (condicional a dois certificados intervalares externos, `D₃ ≤ 0,0939` e
  `D₂₅₆ ≤ 0,00823372`): `Q_N ≤ Q₁` para todo `N` com `N + 2 ≤ 2¹⁶⁵` (≈ 4,7·10⁴⁹), e
  `isGreatest_cert`: nessa janela a constante ótima é `D₁ log 3`.
  `D₂₅₆` é o certificado de `pesquisa/rodada3/certificado_D256` (a mesma hipótese de
  `ContracaoDN.cert_Dinf_numerico`); `D₃` é o certificado de `numerics/produtores_O1.py` (parte B),
  em frações exatas com as cotas de `γ, π, log 2, log 3, log π` deste kernel, módulo a fórmula de
  Vasyunin para `G₁₃` e `G₂₃`.

Nada aqui decide O1: `2¹⁶⁵` é finito, e acima da janela um teto constante de `D_N` multiplicado por
`log(N + 2)` cresce sem limite. O1 continua OPEN_MATH (é mais forte que RH).

Classificação: **consequência** (de `GramDois.D1_cotas`, `GramDois.D2_cotas`, `GamaCotas.log3_cotas`).
-/

open Real Set

namespace ATK.ProdutorO1

open ATK.Conditional.Riemann (DN DN_nonneg UniformLogBound)
open ATK.RiemannConcrete (DN_antitone DN_zero_le_one)

/-- `Q_N = D_N log(N + 2)`: a quantidade que O1 limita. -/
noncomputable def Q (N : ℕ) : ℝ := DN N * Real.log ((N : ℝ) + 2)

theorem log_pos_N (N : ℕ) : 0 < Real.log ((N : ℝ) + 2) := by
  apply Real.log_pos
  have h : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

theorem Q_nonneg (N : ℕ) : 0 ≤ Q N := mul_nonneg (DN_nonneg N) (log_pos_N N).le

/-- `D_N ≤ K/log(N + 2) ⟺ Q_N ≤ K`. -/
theorem le_iff_Q (K : ℝ) (N : ℕ) : DN N ≤ K / Real.log ((N : ℝ) + 2) ↔ Q N ≤ K := by
  unfold Q
  rw [le_div_iff₀ (log_pos_N N)]

/-- **O1 ⟺ `Q_N` limitada.** -/
theorem uniformLogBound_iff : UniformLogBound ↔ BddAbove (Set.range Q) := by
  unfold UniformLogBound
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (le_iff_Q K N).1 (hK N)
  · rintro ⟨K, hK⟩
    exact ⟨K, fun N => (le_iff_Q K N).2 (hK (Set.mem_range_self N))⟩

/-- Cota de `Q_N` a partir de cotas de `D_N` e de `log(N + 2)`. -/
theorem Q_le_of {N : ℕ} {U L : ℝ} (hD : DN N ≤ U) (hL : Real.log ((N : ℝ) + 2) ≤ L) :
    Q N ≤ U * L :=
  mul_le_mul hD hL (log_pos_N N).le ((DN_nonneg N).trans hD)

theorem log_two_lt : Real.log 2 < 6931471808 / 10 ^ 10 := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `log 25 < 3,2198`, de `log 25 = 3 log 2 + log 3 + log(25/24)` e `log(25/24) ≤ 1/24`. -/
theorem log_25_lt : Real.log 25 < 32198 / 10 ^ 4 := by
  have h24 : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by
    have e : (24 : ℝ) = 2 ^ 3 * 3 := by norm_num
    rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hm := Real.log_mul (x := 24) (y := 25 / 24) (by norm_num) (by norm_num)
  have hq : Real.log (25 / 24) ≤ 25 / 24 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 := log_two_lt
  obtain ⟨-, h3⟩ := ATK.GamaCotas.log3_cotas
  have e25 : (24 : ℝ) * (25 / 24) = 25 := by norm_num
  rw [e25] at hm
  linarith

/-- `log(2ⁿ) = n log 2`. -/
theorem log_pow_two (n : ℕ) : Real.log ((2 : ℝ) ^ n) = n * Real.log 2 := Real.log_pow 2 n

/-- `log(N + 2) ≤ n log 2` quando `N + 2 ≤ 2ⁿ`. -/
theorem log_le_pow_two {N n : ℕ} (h : (N : ℝ) + 2 ≤ 2 ^ n) :
    Real.log ((N : ℝ) + 2) ≤ n * Real.log 2 := by
  rw [← log_pow_two]
  exact Real.log_le_log (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith) h

/-! ## A constante de O1 -/

/-- **`Q₁ = D₁ log 3 > 0,9428`.** -/
theorem Q_um_gt : (9428 / 10 ^ 4 : ℝ) < Q 1 := by
  have e : Q 1 = DN 1 * Real.log 3 := by
    unfold Q
    congr 1
    norm_num
  rw [e]
  obtain ⟨h1, -⟩ := ATK.GramDois.D1_cotas
  obtain ⟨h3, -⟩ := ATK.GamaCotas.log3_cotas
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h3)]

/-- **Toda constante de O1 é `> 0,9428`.** -/
theorem K_gt {K : ℝ} (hK : ∀ N : ℕ, DN N ≤ K / Real.log ((N : ℝ) + 2)) : (9428 / 10 ^ 4 : ℝ) < K :=
  Q_um_gt.trans_le ((le_iff_Q K 1).1 (hK 1))

/-- **O1 com `K ≤ 0,9428` é falsa** (contraexemplo: `N = 1`). -/
theorem O1_falha {K : ℝ} (hK : K ≤ 9428 / 10 ^ 4) :
    ¬ ∀ N : ℕ, DN N ≤ K / Real.log ((N : ℝ) + 2) :=
  fun h => (not_lt.2 hK) (K_gt h)

/-! ## A janela certificada no kernel: `N ≤ 23` -/

theorem Q_zero_le : Q 0 ≤ 9428 / 10 ^ 4 := by
  have e : Q 0 = DN 0 * Real.log 2 := by
    unfold Q
    congr 1
    norm_num
  rw [e]
  have h := mul_le_of_le_one_left log_two_pos.le DN_zero_le_one
  have h2 := log_two_lt
  linarith

theorem Q_le_de_dois {N : ℕ} (h2 : 2 ≤ N) (h23 : N ≤ 23) : Q N ≤ 9428 / 10 ^ 4 := by
  have hD : DN N ≤ 29 / 100 := (DN_antitone h2).trans ATK.GramDois.D2_cotas.2.le
  have hL : Real.log ((N : ℝ) + 2) ≤ Real.log 25 := by
    apply Real.log_le_log
    · have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    · have : (N : ℝ) ≤ 23 := by exact_mod_cast h23
      linarith
  have h := Q_le_of hD (hL.trans log_25_lt.le)
  linarith

/-- **`Q_N ≤ Q₁` para `N ≤ 23`** (incondicional). -/
theorem Q_le_Q_um_ate_23 {N : ℕ} (hN : N ≤ 23) : Q N ≤ Q 1 := by
  have h1 := Q_um_gt
  rcases Nat.lt_or_ge N 2 with h | h
  · interval_cases N
    · linarith [Q_zero_le]
    · exact le_rfl
  · linarith [Q_le_de_dois h hN]

/-- **Na janela `N ≤ 23`, a constante ótima de O1 é `D₁ log 3`.** -/
theorem isGreatest_ate_23 : IsGreatest (Q '' {N : ℕ | N ≤ 23}) (Q 1) := by
  refine ⟨⟨1, by norm_num, rfl⟩, ?_⟩
  rintro _ ⟨N, hN, rfl⟩
  exact Q_le_Q_um_ate_23 hN

/-! ## A janela condicional a dois certificados intervalares: `N + 2 ≤ 2¹⁶⁵` -/

/-- Certificado intervalar externo de `D₃` (`numerics/produtores_O1.py`, parte B). -/
def CertD3 : Prop := DN 3 ≤ 939 / 10 ^ 4

/-- Certificado intervalar externo de `D₂₅₆` (`pesquisa/rodada3/certificado_D256`). -/
def CertD256 : Prop := DN 256 ≤ 823372 / 10 ^ 8

theorem Q_le_de_tres (h3 : CertD3) {N : ℕ} (hN3 : 3 ≤ N) (hN : (N : ℝ) + 2 ≤ 2 ^ 14) :
    Q N ≤ 9428 / 10 ^ 4 := by
  have hD : DN N ≤ 939 / 10 ^ 4 := (DN_antitone hN3).trans h3
  have h := Q_le_of hD (log_le_pow_two hN)
  have h2 := log_two_lt
  push_cast at h
  linarith

theorem Q_le_de_256 (h256 : CertD256) {N : ℕ} (hN256 : 256 ≤ N) (hN : (N : ℝ) + 2 ≤ 2 ^ 165) :
    Q N ≤ 9428 / 10 ^ 4 := by
  have hD : DN N ≤ 823372 / 10 ^ 8 := (DN_antitone hN256).trans h256
  have h := Q_le_of hD (log_le_pow_two hN)
  have h2 := log_two_lt
  push_cast at h
  linarith

/-- **`Q_N ≤ Q₁` para todo `N` com `N + 2 ≤ 2¹⁶⁵`**, sob os certificados de `D₃` e `D₂₅₆`. -/
theorem Q_le_Q_um_cert (h3 : CertD3) (h256 : CertD256) {N : ℕ} (hN : (N : ℝ) + 2 ≤ 2 ^ 165) :
    Q N ≤ Q 1 := by
  have h1 := Q_um_gt
  rcases Nat.lt_or_ge N 3 with h | h
  · exact Q_le_Q_um_ate_23 (by omega)
  rcases Nat.lt_or_ge N 256 with h' | h'
  · have hN14 : (N : ℝ) + 2 ≤ 2 ^ 14 := by
      have : (N : ℝ) ≤ 255 := by exact_mod_cast (show N ≤ 255 by omega)
      norm_num
      linarith
    linarith [Q_le_de_tres h3 h hN14]
  · linarith [Q_le_de_256 h256 h' hN]

/-- **Na janela `N + 2 ≤ 2¹⁶⁵`, a constante ótima de O1 é `D₁ log 3`** (sob `CertD3`, `CertD256`). -/
theorem isGreatest_cert (h3 : CertD3) (h256 : CertD256) :
    IsGreatest (Q '' {N : ℕ | (N : ℝ) + 2 ≤ 2 ^ 165}) (Q 1) := by
  refine ⟨⟨1, by norm_num, rfl⟩, ?_⟩
  rintro _ ⟨N, hN, rfl⟩
  exact Q_le_Q_um_cert h3 h256 hN


/-- Certificado de D₃ agora produzido no kernel a partir do resíduo concreto, sem hipótese externa. -/
theorem certD3_proved : CertD3 := by
  unfold CertD3
  convert ExactD3.D3_actual_bound using 1 <;> norm_num

/-- O limite na janela inicial não requer mais o parâmetro h3. -/
theorem Q_le_de_tres_proved {N : ℕ} (hN3 : 3 ≤ N) (hN : (N : ℝ) + 2 ≤ 2 ^ 14) :
    Q N ≤ 9428 / 10 ^ 4 :=
  Q_le_de_tres certD3_proved hN3 hN

/-- Só D₂₅₆ fica como hipótese externa na janela até 2^165. -/
theorem Q_le_Q_um_certD256 (h256 : CertD256) {N : ℕ} (hN : (N : ℝ) + 2 ≤ 2 ^ 165) :
    Q N ≤ Q 1 :=
  Q_le_Q_um_cert certD3_proved h256 hN

/-- A existência do máximo de Q na janela finita usa apenas o certificado D₂₅₆. -/
theorem isGreatest_certD256 (h256 : CertD256) :
    IsGreatest (Q '' {N : ℕ | (N : ℝ) + 2 ≤ 2 ^ 165}) (Q 1) :=
  isGreatest_cert certD3_proved h256

end ATK.ProdutorO1

#print axioms ATK.ProdutorO1.uniformLogBound_iff
#print axioms ATK.ProdutorO1.Q_um_gt
#print axioms ATK.ProdutorO1.K_gt
#print axioms ATK.ProdutorO1.O1_falha
#print axioms ATK.ProdutorO1.Q_le_Q_um_ate_23
#print axioms ATK.ProdutorO1.isGreatest_ate_23
#print axioms ATK.ProdutorO1.Q_le_Q_um_cert
#print axioms ATK.ProdutorO1.isGreatest_cert

#print axioms ATK.ProdutorO1.certD3_proved
#print axioms ATK.ProdutorO1.Q_le_de_tres_proved
#print axioms ATK.ProdutorO1.Q_le_Q_um_certD256
#print axioms ATK.ProdutorO1.isGreatest_certD256
