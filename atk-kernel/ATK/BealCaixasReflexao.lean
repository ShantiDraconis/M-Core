import ATK.ObligationChains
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

/-- Caixa `B = 10` (bases e expoentes ≤ 10), verificada pelo kernel. Em `B = 14` o kernel estoura a
memória do ambiente (tentativa registrada em 22/12/2026); `decide` direto sobre `caixaDec` estoura já
em `B = 8`. -/
theorem caixa10 : bealCaixa 10 := chk_correto (by decide +kernel)

end ATK.BealCaixasReflexao
#print axioms ATK.BealCaixasReflexao.caixa10
