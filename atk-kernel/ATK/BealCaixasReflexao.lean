import ATK.UnifiedObligations
open ATK.UnifiedObligations

namespace ATK.BealCaixasReflexao

/-- Verificador booleano da caixa `B`: para cada `(a,x,b,y)` calcula `s = aˣ + bʸ` uma vez e
testa todos os `(c,z)`; um acerto exige `gcd(a,b,c) ≠ 1`. -/
def chk (B : ℕ) : Bool :=
  (List.range (B+1)).all fun a => (List.range (B+1)).all fun x =>
  (List.range (B+1)).all fun b => (List.range (B+1)).all fun y =>
    !(0 < a && 2 < x && 0 < b && 2 < y) ||
    (let s := a ^ x + b ^ y
     (List.range (B+1)).all fun c => (List.range (B+1)).all fun z =>
       !(0 < c && 2 < z && s == c ^ z) || Nat.gcd (Nat.gcd a b) c != 1)

theorem chk_correto {B : ℕ} (h : chk B = true) : bealCaixa B := by
  intro a b c x y z ha hb hc hx hy hz a0 b0 c0 x2 y2 z2 he
  simp only [chk, List.all_eq_true, List.mem_range] at h
  have h1 := h a (by omega) x (by omega) b (by omega) y (by omega)
  have hl : (0 < a && 2 < x && 0 < b && 2 < y) = true := by simp [a0, x2, b0, y2]
  rw [hl] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 c (by omega) z (by omega)
  have hr : (0 < c && 2 < z && (a ^ x + b ^ y == c ^ z)) = true := by simp [c0, z2, he]
  rw [hr] at h2
  simp only [Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at h2
  obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd h2
  exact ⟨p, hp.1, hp.2.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)),
    hp.2.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)), hp.2.trans (Nat.gcd_dvd_right _ _)⟩

/-- Same finite condition, factored by the two left bases. Separate kernel
checks prevent the exponential memory spike of one giant Boolean reduction. -/
def chkAB (B a b : ℕ) : Bool :=
  (List.range (B+1)).all fun x => (List.range (B+1)).all fun y =>
    !(0 < a && 2 < x && 0 < b && 2 < y) ||
    (let s := a ^ x + b ^ y
     (List.range (B+1)).all fun c => (List.range (B+1)).all fun z =>
       !(0 < c && 2 < z && s == c ^ z) || Nat.gcd (Nat.gcd a b) c != 1)

theorem chkAB_correto {B : ℕ} (h : ∀ a b, a ≤ B → b ≤ B → chkAB B a b = true) :
    bealCaixa B := by
  apply chk_correto
  simp only [chk, List.all_eq_true, List.mem_range]
  intro a ha x hx b hb
  have hh := h a b (by omega) (by omega)
  simp only [chkAB, List.all_eq_true, List.mem_range] at hh
  exact hh x hx

private theorem ck10_0_0 : chkAB 10 0 0 = true := by decide +kernel
private theorem ck10_0_1 : chkAB 10 0 1 = true := by decide +kernel
private theorem ck10_0_2 : chkAB 10 0 2 = true := by decide +kernel
private theorem ck10_0_3 : chkAB 10 0 3 = true := by decide +kernel
private theorem ck10_0_4 : chkAB 10 0 4 = true := by decide +kernel
private theorem ck10_0_5 : chkAB 10 0 5 = true := by decide +kernel
private theorem ck10_0_6 : chkAB 10 0 6 = true := by decide +kernel
private theorem ck10_0_7 : chkAB 10 0 7 = true := by decide +kernel
private theorem ck10_0_8 : chkAB 10 0 8 = true := by decide +kernel
private theorem ck10_0_9 : chkAB 10 0 9 = true := by decide +kernel
private theorem ck10_0_10 : chkAB 10 0 10 = true := by decide +kernel
private theorem ck10_1_0 : chkAB 10 1 0 = true := by decide +kernel
private theorem ck10_1_1 : chkAB 10 1 1 = true := by decide +kernel
private theorem ck10_1_2 : chkAB 10 1 2 = true := by decide +kernel
private theorem ck10_1_3 : chkAB 10 1 3 = true := by decide +kernel
private theorem ck10_1_4 : chkAB 10 1 4 = true := by decide +kernel
private theorem ck10_1_5 : chkAB 10 1 5 = true := by decide +kernel
private theorem ck10_1_6 : chkAB 10 1 6 = true := by decide +kernel
private theorem ck10_1_7 : chkAB 10 1 7 = true := by decide +kernel
private theorem ck10_1_8 : chkAB 10 1 8 = true := by decide +kernel
private theorem ck10_1_9 : chkAB 10 1 9 = true := by decide +kernel
private theorem ck10_1_10 : chkAB 10 1 10 = true := by decide +kernel
private theorem ck10_2_0 : chkAB 10 2 0 = true := by decide +kernel
private theorem ck10_2_1 : chkAB 10 2 1 = true := by decide +kernel
private theorem ck10_2_2 : chkAB 10 2 2 = true := by decide +kernel
private theorem ck10_2_3 : chkAB 10 2 3 = true := by decide +kernel
private theorem ck10_2_4 : chkAB 10 2 4 = true := by decide +kernel
private theorem ck10_2_5 : chkAB 10 2 5 = true := by decide +kernel
private theorem ck10_2_6 : chkAB 10 2 6 = true := by decide +kernel
private theorem ck10_2_7 : chkAB 10 2 7 = true := by decide +kernel
private theorem ck10_2_8 : chkAB 10 2 8 = true := by decide +kernel
private theorem ck10_2_9 : chkAB 10 2 9 = true := by decide +kernel
private theorem ck10_2_10 : chkAB 10 2 10 = true := by decide +kernel
private theorem ck10_3_0 : chkAB 10 3 0 = true := by decide +kernel
private theorem ck10_3_1 : chkAB 10 3 1 = true := by decide +kernel
private theorem ck10_3_2 : chkAB 10 3 2 = true := by decide +kernel
private theorem ck10_3_3 : chkAB 10 3 3 = true := by decide +kernel
private theorem ck10_3_4 : chkAB 10 3 4 = true := by decide +kernel
private theorem ck10_3_5 : chkAB 10 3 5 = true := by decide +kernel
private theorem ck10_3_6 : chkAB 10 3 6 = true := by decide +kernel
private theorem ck10_3_7 : chkAB 10 3 7 = true := by decide +kernel
private theorem ck10_3_8 : chkAB 10 3 8 = true := by decide +kernel
private theorem ck10_3_9 : chkAB 10 3 9 = true := by decide +kernel
private theorem ck10_3_10 : chkAB 10 3 10 = true := by decide +kernel
private theorem ck10_4_0 : chkAB 10 4 0 = true := by decide +kernel
private theorem ck10_4_1 : chkAB 10 4 1 = true := by decide +kernel
private theorem ck10_4_2 : chkAB 10 4 2 = true := by decide +kernel
private theorem ck10_4_3 : chkAB 10 4 3 = true := by decide +kernel
private theorem ck10_4_4 : chkAB 10 4 4 = true := by decide +kernel
private theorem ck10_4_5 : chkAB 10 4 5 = true := by decide +kernel
private theorem ck10_4_6 : chkAB 10 4 6 = true := by decide +kernel
private theorem ck10_4_7 : chkAB 10 4 7 = true := by decide +kernel
private theorem ck10_4_8 : chkAB 10 4 8 = true := by decide +kernel
private theorem ck10_4_9 : chkAB 10 4 9 = true := by decide +kernel
private theorem ck10_4_10 : chkAB 10 4 10 = true := by decide +kernel
private theorem ck10_5_0 : chkAB 10 5 0 = true := by decide +kernel
private theorem ck10_5_1 : chkAB 10 5 1 = true := by decide +kernel
private theorem ck10_5_2 : chkAB 10 5 2 = true := by decide +kernel
private theorem ck10_5_3 : chkAB 10 5 3 = true := by decide +kernel
private theorem ck10_5_4 : chkAB 10 5 4 = true := by decide +kernel
private theorem ck10_5_5 : chkAB 10 5 5 = true := by decide +kernel
private theorem ck10_5_6 : chkAB 10 5 6 = true := by decide +kernel
private theorem ck10_5_7 : chkAB 10 5 7 = true := by decide +kernel
private theorem ck10_5_8 : chkAB 10 5 8 = true := by decide +kernel
private theorem ck10_5_9 : chkAB 10 5 9 = true := by decide +kernel
private theorem ck10_5_10 : chkAB 10 5 10 = true := by decide +kernel
private theorem ck10_6_0 : chkAB 10 6 0 = true := by decide +kernel
private theorem ck10_6_1 : chkAB 10 6 1 = true := by decide +kernel
private theorem ck10_6_2 : chkAB 10 6 2 = true := by decide +kernel
private theorem ck10_6_3 : chkAB 10 6 3 = true := by decide +kernel
private theorem ck10_6_4 : chkAB 10 6 4 = true := by decide +kernel
private theorem ck10_6_5 : chkAB 10 6 5 = true := by decide +kernel
private theorem ck10_6_6 : chkAB 10 6 6 = true := by decide +kernel
private theorem ck10_6_7 : chkAB 10 6 7 = true := by decide +kernel
private theorem ck10_6_8 : chkAB 10 6 8 = true := by decide +kernel
private theorem ck10_6_9 : chkAB 10 6 9 = true := by decide +kernel
private theorem ck10_6_10 : chkAB 10 6 10 = true := by decide +kernel
private theorem ck10_7_0 : chkAB 10 7 0 = true := by decide +kernel
private theorem ck10_7_1 : chkAB 10 7 1 = true := by decide +kernel
private theorem ck10_7_2 : chkAB 10 7 2 = true := by decide +kernel
private theorem ck10_7_3 : chkAB 10 7 3 = true := by decide +kernel
private theorem ck10_7_4 : chkAB 10 7 4 = true := by decide +kernel
private theorem ck10_7_5 : chkAB 10 7 5 = true := by decide +kernel
private theorem ck10_7_6 : chkAB 10 7 6 = true := by decide +kernel
private theorem ck10_7_7 : chkAB 10 7 7 = true := by decide +kernel
private theorem ck10_7_8 : chkAB 10 7 8 = true := by decide +kernel
private theorem ck10_7_9 : chkAB 10 7 9 = true := by decide +kernel
private theorem ck10_7_10 : chkAB 10 7 10 = true := by decide +kernel
private theorem ck10_8_0 : chkAB 10 8 0 = true := by decide +kernel
private theorem ck10_8_1 : chkAB 10 8 1 = true := by decide +kernel
private theorem ck10_8_2 : chkAB 10 8 2 = true := by decide +kernel
private theorem ck10_8_3 : chkAB 10 8 3 = true := by decide +kernel
private theorem ck10_8_4 : chkAB 10 8 4 = true := by decide +kernel
private theorem ck10_8_5 : chkAB 10 8 5 = true := by decide +kernel
private theorem ck10_8_6 : chkAB 10 8 6 = true := by decide +kernel
private theorem ck10_8_7 : chkAB 10 8 7 = true := by decide +kernel
private theorem ck10_8_8 : chkAB 10 8 8 = true := by decide +kernel
private theorem ck10_8_9 : chkAB 10 8 9 = true := by decide +kernel
private theorem ck10_8_10 : chkAB 10 8 10 = true := by decide +kernel
private theorem ck10_9_0 : chkAB 10 9 0 = true := by decide +kernel
private theorem ck10_9_1 : chkAB 10 9 1 = true := by decide +kernel
private theorem ck10_9_2 : chkAB 10 9 2 = true := by decide +kernel
private theorem ck10_9_3 : chkAB 10 9 3 = true := by decide +kernel
private theorem ck10_9_4 : chkAB 10 9 4 = true := by decide +kernel
private theorem ck10_9_5 : chkAB 10 9 5 = true := by decide +kernel
private theorem ck10_9_6 : chkAB 10 9 6 = true := by decide +kernel
private theorem ck10_9_7 : chkAB 10 9 7 = true := by decide +kernel
private theorem ck10_9_8 : chkAB 10 9 8 = true := by decide +kernel
private theorem ck10_9_9 : chkAB 10 9 9 = true := by decide +kernel
private theorem ck10_9_10 : chkAB 10 9 10 = true := by decide +kernel
private theorem ck10_10_0 : chkAB 10 10 0 = true := by decide +kernel
private theorem ck10_10_1 : chkAB 10 10 1 = true := by decide +kernel
private theorem ck10_10_2 : chkAB 10 10 2 = true := by decide +kernel
private theorem ck10_10_3 : chkAB 10 10 3 = true := by decide +kernel
private theorem ck10_10_4 : chkAB 10 10 4 = true := by decide +kernel
private theorem ck10_10_5 : chkAB 10 10 5 = true := by decide +kernel
private theorem ck10_10_6 : chkAB 10 10 6 = true := by decide +kernel
private theorem ck10_10_7 : chkAB 10 10 7 = true := by decide +kernel
private theorem ck10_10_8 : chkAB 10 10 8 = true := by decide +kernel
private theorem ck10_10_9 : chkAB 10 10 9 = true := by decide +kernel
private theorem ck10_10_10 : chkAB 10 10 10 = true := by decide +kernel
theorem caixa10 : bealCaixa 10 := by
  apply chkAB_correto
  intro a b ha hb
  interval_cases a <;> interval_cases b
  · exact ck10_0_0
  · exact ck10_0_1
  · exact ck10_0_2
  · exact ck10_0_3
  · exact ck10_0_4
  · exact ck10_0_5
  · exact ck10_0_6
  · exact ck10_0_7
  · exact ck10_0_8
  · exact ck10_0_9
  · exact ck10_0_10
  · exact ck10_1_0
  · exact ck10_1_1
  · exact ck10_1_2
  · exact ck10_1_3
  · exact ck10_1_4
  · exact ck10_1_5
  · exact ck10_1_6
  · exact ck10_1_7
  · exact ck10_1_8
  · exact ck10_1_9
  · exact ck10_1_10
  · exact ck10_2_0
  · exact ck10_2_1
  · exact ck10_2_2
  · exact ck10_2_3
  · exact ck10_2_4
  · exact ck10_2_5
  · exact ck10_2_6
  · exact ck10_2_7
  · exact ck10_2_8
  · exact ck10_2_9
  · exact ck10_2_10
  · exact ck10_3_0
  · exact ck10_3_1
  · exact ck10_3_2
  · exact ck10_3_3
  · exact ck10_3_4
  · exact ck10_3_5
  · exact ck10_3_6
  · exact ck10_3_7
  · exact ck10_3_8
  · exact ck10_3_9
  · exact ck10_3_10
  · exact ck10_4_0
  · exact ck10_4_1
  · exact ck10_4_2
  · exact ck10_4_3
  · exact ck10_4_4
  · exact ck10_4_5
  · exact ck10_4_6
  · exact ck10_4_7
  · exact ck10_4_8
  · exact ck10_4_9
  · exact ck10_4_10
  · exact ck10_5_0
  · exact ck10_5_1
  · exact ck10_5_2
  · exact ck10_5_3
  · exact ck10_5_4
  · exact ck10_5_5
  · exact ck10_5_6
  · exact ck10_5_7
  · exact ck10_5_8
  · exact ck10_5_9
  · exact ck10_5_10
  · exact ck10_6_0
  · exact ck10_6_1
  · exact ck10_6_2
  · exact ck10_6_3
  · exact ck10_6_4
  · exact ck10_6_5
  · exact ck10_6_6
  · exact ck10_6_7
  · exact ck10_6_8
  · exact ck10_6_9
  · exact ck10_6_10
  · exact ck10_7_0
  · exact ck10_7_1
  · exact ck10_7_2
  · exact ck10_7_3
  · exact ck10_7_4
  · exact ck10_7_5
  · exact ck10_7_6
  · exact ck10_7_7
  · exact ck10_7_8
  · exact ck10_7_9
  · exact ck10_7_10
  · exact ck10_8_0
  · exact ck10_8_1
  · exact ck10_8_2
  · exact ck10_8_3
  · exact ck10_8_4
  · exact ck10_8_5
  · exact ck10_8_6
  · exact ck10_8_7
  · exact ck10_8_8
  · exact ck10_8_9
  · exact ck10_8_10
  · exact ck10_9_0
  · exact ck10_9_1
  · exact ck10_9_2
  · exact ck10_9_3
  · exact ck10_9_4
  · exact ck10_9_5
  · exact ck10_9_6
  · exact ck10_9_7
  · exact ck10_9_8
  · exact ck10_9_9
  · exact ck10_9_10
  · exact ck10_10_0
  · exact ck10_10_1
  · exact ck10_10_2
  · exact ck10_10_3
  · exact ck10_10_4
  · exact ck10_10_5
  · exact ck10_10_6
  · exact ck10_10_7
  · exact ck10_10_8
  · exact ck10_10_9
  · exact ck10_10_10

end ATK.BealCaixasReflexao
#print axioms ATK.BealCaixasReflexao.caixa10
