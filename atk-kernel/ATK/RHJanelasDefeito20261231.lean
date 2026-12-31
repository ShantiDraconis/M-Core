import ATK.ZetaSimetria

-- Serve a: rh (só RH até altura finita; não é baixa da folha). Fase 4 do plano de 31/12:
-- operador de defeito D(a,b) = #zeros fora da reta em (a,b], composição das janelas 1278–1287.

/-! # Operador de defeito por janela (RH numérico)

`Z` = zeros de ζ na faixa crítica (`ATK.ZetaSimetria.Z`). Janela semiaberta `(a,b]` em `Im s`.

* `D a b = #{s ∈ Z : a < Im s ≤ b, Re s ≠ 1/2}` ∈ ℕ (= `N(a,b) − N_reta(a,b)` quando finito).
* Aditividade: `D a c = D a b + D b c` para `a ≤ b ≤ c` (janelas disjuntas, nenhum extremo contado duas vezes).
* `D a c = 0 ↔ D a b = 0 ∧ D b c = 0`, e `D a b = 0 ↔ RH na janela`.
* Sem finitude: RH em `(a,c]` ⇔ RH em `(a,b]` e em `(b,c]`.
* Cadeia das linhas 1278–1287: Platt–Trudgian (até 3 000 175 332 800) + 9 janelas ⇒ RH até
  3 000 184 822 471 no semiplano superior, e a recíproca: RH até essa altura dá cada janela.

As janelas continuam hipóteses nomeadas (certificados Arb fora do kernel). Nada aqui prova RH. -/

namespace ATK.RHJanelas
open ATK.ZetaSimetria

/-- Zeros não triviais com `a < Im s ≤ b`. -/
def Janela (a b : ℝ) : Set ℂ := {s | s ∈ Z ∧ a < s.im ∧ s.im ≤ b}

/-- Zeros da janela fora da reta crítica. -/
def Fora (a b : ℝ) : Set ℂ := {s | s ∈ Janela a b ∧ s.re ≠ 1 / 2}

/-- Operador de defeito `D(a,b) ∈ ℕ`. -/
noncomputable def D (a b : ℝ) : ℕ := (Fora a b).ncard

/-- RH na janela `(a,b]`. -/
def NaReta (a b : ℝ) : Prop := ∀ s ∈ Janela a b, s.re = 1 / 2

/-- RH até a altura `T` no semiplano superior. -/
def RHateSup (T : ℝ) : Prop := ∀ s ∈ Z, 0 < s.im → s.im ≤ T → s.re = 1 / 2

theorem naReta_iff_fora_empty (a b : ℝ) : NaReta a b ↔ Fora a b = ∅ := by
  constructor
  · intro h; ext s; simp only [Fora, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]; exact h s
  · intro h s hs; by_contra hne
    have : s ∈ Fora a b := ⟨hs, hne⟩
    rw [h] at this; exact this

theorem fora_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Fora a c = Fora a b ∪ Fora b c := by
  ext s
  simp only [Fora, Janela, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hz, h1, h2⟩, hr⟩
    by_cases hb : s.im ≤ b
    · exact Or.inl ⟨⟨hz, h1, hb⟩, hr⟩
    · exact Or.inr ⟨⟨hz, lt_of_not_ge hb, h2⟩, hr⟩
  · rintro (⟨⟨hz, h1, h2⟩, hr⟩ | ⟨⟨hz, h1, h2⟩, hr⟩)
    · exact ⟨⟨hz, h1, le_trans h2 hbc⟩, hr⟩
    · exact ⟨⟨hz, lt_of_le_of_lt hab h1, h2⟩, hr⟩

theorem fora_disjoint (a b c : ℝ) : Disjoint (Fora a b) (Fora b c) := by
  rw [Set.disjoint_left]
  rintro s ⟨⟨_, _, h2⟩, _⟩ ⟨⟨_, h1, _⟩, _⟩
  exact absurd h2 (not_le.mpr h1)

/-- Aditividade do defeito. -/
theorem D_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf1 : (Fora a b).Finite) (hf2 : (Fora b c).Finite) : D a c = D a b + D b c := by
  unfold D; rw [fora_union hab hbc]
  exact Set.ncard_union_eq (fora_disjoint a b c) hf1 hf2

/-- `D = 0` é RH na janela (com janela finita). -/
theorem D_eq_zero_iff {a b : ℝ} (hf : (Fora a b).Finite) : D a b = 0 ↔ NaReta a b := by
  rw [naReta_iff_fora_empty]; exact Set.ncard_eq_zero hf

theorem D_zero_iff_both {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf1 : (Fora a b).Finite) (hf2 : (Fora b c).Finite) :
    D a c = 0 ↔ D a b = 0 ∧ D b c = 0 := by
  rw [D_add hab hbc hf1 hf2]; omega

/-- Sem finitude: a janela composta está na reta sse as duas partes estão. -/
theorem naReta_trans {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    NaReta a c ↔ NaReta a b ∧ NaReta b c := by
  simp only [naReta_iff_fora_empty, fora_union hab hbc, Set.union_empty_iff]

theorem rhate_estende {T₀ T₁ : ℝ} (h : RHateSup T₀) (hJ : NaReta T₀ T₁) : RHateSup T₁ := by
  intro s hs hpos hT
  by_cases h0 : s.im ≤ T₀
  · exact h s hs hpos h0
  · exact hJ s ⟨hs, lt_of_not_ge h0, hT⟩

theorem naReta_of_rhate {T₀ T₁ : ℝ} (h0 : 0 ≤ T₀) (h : RHateSup T₁) : NaReta T₀ T₁ :=
  fun s ⟨hs, h1, h2⟩ => h s hs (lt_of_le_of_lt h0 h1) h2

theorem rhate_mono {T₀ T₁ : ℝ} (hle : T₀ ≤ T₁) (h : RHateSup T₁) : RHateSup T₀ :=
  fun s hs hp hT => h s hs hp (le_trans hT hle)

/-! ## As janelas das linhas 1278–1287 (limites de `clay-riemann-proof`) -/

/-- 1278: Platt–Trudgian 2021, RH até 3 000 175 332 800 (semiplano superior). -/
def PT : Prop := RHateSup 3000175332800
/-- 1279: janela Arb 2026. -/
def J1279 : Prop := NaReta 3000175332800 3000175342471
/-- 1280–1287 e a janela da continuação. -/
def JC : Prop := NaReta 3000175342471 3000175822471
def Jb : Prop := NaReta 3000175822471 3000177742471
def Jc : Prop := NaReta 3000177742471 3000180142471
def Jd : Prop := NaReta 3000180142471 3000181222471
def Je : Prop := NaReta 3000181222471 3000181942471
def Jf : Prop := NaReta 3000181942471 3000182662471
def Jg : Prop := NaReta 3000182662471 3000183382471
def Jh : Prop := NaReta 3000183382471 3000184102471
def Ji : Prop := NaReta 3000184102471 3000184822471

/-- Composição: Platt–Trudgian e as dez janelas dão RH até 3 000 184 822 471. -/
theorem cadeia (hPT : PT) (h1 : J1279) (hC : JC) (hb : Jb) (hc : Jc) (hd : Jd) (he : Je)
    (hf : Jf) (hg : Jg) (hh : Jh) (hi : Ji) : RHateSup 3000184822471 :=
  rhate_estende (rhate_estende (rhate_estende (rhate_estende (rhate_estende (rhate_estende
    (rhate_estende (rhate_estende (rhate_estende (rhate_estende hPT h1) hC) hb) hc) hd) he)
    hf) hg) hh) hi

/-- Recíproca: RH até 3 000 184 822 471 dá cada janela; a cadeia não perde nem acrescenta nada. -/
theorem cadeia_iff : RHateSup 3000184822471 ↔
    PT ∧ J1279 ∧ JC ∧ Jb ∧ Jc ∧ Jd ∧ Je ∧ Jf ∧ Jg ∧ Jh ∧ Ji := by
  constructor
  · intro h
    exact ⟨rhate_mono (by norm_num) h,
      naReta_of_rhate (by norm_num) (rhate_mono (by norm_num) h),
      naReta_of_rhate (by norm_num) (rhate_mono (by norm_num) h),
      naReta_of_rhate (by norm_num) (rhate_mono (by norm_num) h),
      naReta_of_rhate (by norm_num) (rhate_mono (by norm_num) h),
      naReta_of_rhate (by norm_num) (rhate_mono (by norm_num) h),
      naReta_of_rhate (by norm_num) (rhate_mono (by norm_num) h),
      naReta_of_rhate (by norm_num) (rhate_mono (by norm_num) h),
      naReta_of_rhate (by norm_num) (rhate_mono (by norm_num) h),
      naReta_of_rhate (by norm_num) (rhate_mono (by norm_num) h),
      naReta_of_rhate (by norm_num) h⟩
  · rintro ⟨hPT, h1, hC, hb, hc, hd, he, hf, hg, hh, hi⟩
    exact cadeia hPT h1 hC hb hc hd he hf hg hh hi

/-- A janela da continuação (342 471 → 822 471) é exatamente as quatro faixas de 120 000. -/
theorem JC_iff_faixas : JC ↔ NaReta 3000175342471 3000175462471 ∧
    NaReta 3000175462471 3000175582471 ∧ NaReta 3000175582471 3000175702471 ∧
    NaReta 3000175702471 3000175822471 := by
  unfold JC
  rw [naReta_trans (b := 3000175462471) (by norm_num) (by norm_num),
    naReta_trans (a := 3000175462471) (b := 3000175582471) (by norm_num) (by norm_num),
    naReta_trans (a := 3000175582471) (b := 3000175702471) (by norm_num) (by norm_num)]

#print axioms naReta_iff_fora_empty
#print axioms fora_union
#print axioms D_add
#print axioms D_eq_zero_iff
#print axioms D_zero_iff_both
#print axioms naReta_trans
#print axioms rhate_estende
#print axioms cadeia
#print axioms cadeia_iff
#print axioms JC_iff_faixas
end ATK.RHJanelas
