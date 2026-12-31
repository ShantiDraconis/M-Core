/-! Gerado por motor.py em 2026-12-31T00:58Z. Não editar à mão. -/
/-!
# SGD · núcleo do motor de filtros diofantinos (só Lean core)

`checkFiltro m p x y z` percorre todos os resíduos `a, b, c < m`. `filtro_correto` transforma
`checkFiltro … = true` (verificado pelo kernel) em um teorema sobre **todos** os naturais:
toda solução de `a^x + b^y = c^z` tem `p ∣ a ∨ p ∣ b ∨ p ∣ c`, se `p ∣ m`.
-/
namespace ATK.SGD

def checkFiltro (m p x y z : Nat) : Bool :=
  (List.range m).all fun a => (List.range m).all fun b => (List.range m).all fun c =>
    ((a ^ x + b ^ y) % m != c ^ z % m) || a % p == 0 || b % p == 0 || c % p == 0

theorem filtro_correto {m p x y z : Nat} (hm : 0 < m) (hp : p ∣ m)
    (h : checkFiltro m p x y z = true) (a b c : Nat) (he : a ^ x + b ^ y = c ^ z) :
    p ∣ a ∨ p ∣ b ∨ p ∣ c := by
  unfold checkFiltro at h
  rw [List.all_eq_true] at h
  have h1 := h (a % m) (List.mem_range.mpr (Nat.mod_lt a hm))
  rw [List.all_eq_true] at h1
  have h2 := h1 (b % m) (List.mem_range.mpr (Nat.mod_lt b hm))
  rw [List.all_eq_true] at h2
  have h3 := h2 (c % m) (List.mem_range.mpr (Nat.mod_lt c hm))
  have e1 : ((a % m) ^ x + (b % m) ^ y) % m = (a ^ x + b ^ y) % m := by
    rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod]
  have e2 : (c % m) ^ z % m = c ^ z % m := (Nat.pow_mod c z m).symm
  have hmod : ((a % m) ^ x + (b % m) ^ y) % m = (c % m) ^ z % m := by
    rw [e1, he, e2]
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h3
  rcases h3 with ((h3 | h3) | h3) | h3
  · exact absurd hmod h3
  · rw [Nat.mod_mod_of_dvd a hp] at h3
    exact Or.inl (Nat.dvd_of_mod_eq_zero h3)
  · rw [Nat.mod_mod_of_dvd b hp] at h3
    exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h3))
  · rw [Nat.mod_mod_of_dvd c hp] at h3
    exact Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero h3))

/-- Toda solução de a^3 + b^3 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_3_3 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^3 = c^3 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 9). -/
theorem filtro_p3_m9_3_3_3 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 3) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 9) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^3 = c^3 tem 7 ∣ a·b·c (verificado sobre os resíduos mod 7). -/
theorem filtro_p7_m7_3_3_3 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 3) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^3 = c^3 tem 13 ∣ a·b·c (verificado sobre os resíduos mod 13). -/
theorem filtro_p13_m13_3_3_3 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 3) : 13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c :=
  filtro_correto (m := 13) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^3 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_3_4 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^3 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_3_5 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^3 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_3_6 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^3 = c^6 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 9). -/
theorem filtro_p3_m9_3_3_6 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 6) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 9) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^3 = c^6 tem 7 ∣ a·b·c (verificado sobre os resíduos mod 7). -/
theorem filtro_p7_m7_3_3_6 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 6) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^3 = c^6 tem 13 ∣ a·b·c (verificado sobre os resíduos mod 13). -/
theorem filtro_p13_m13_3_3_6 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 6) : 13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c :=
  filtro_correto (m := 13) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^3 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_3_7 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^4 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_4_3 (a b c : Nat) (h : a ^ 3 + b ^ 4 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^4 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_4_4 (a b c : Nat) (h : a ^ 3 + b ^ 4 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^4 = c^4 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_3_4_4 (a b c : Nat) (h : a ^ 3 + b ^ 4 = c ^ 4) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^4 = c^4 tem 5 ∣ a·b·c (verificado sobre os resíduos mod 5). -/
theorem filtro_p5_m5_3_4_4 (a b c : Nat) (h : a ^ 3 + b ^ 4 = c ^ 4) : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  filtro_correto (m := 5) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^4 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_4_5 (a b c : Nat) (h : a ^ 3 + b ^ 4 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^4 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_4_6 (a b c : Nat) (h : a ^ 3 + b ^ 4 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^4 = c^6 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_3_4_6 (a b c : Nat) (h : a ^ 3 + b ^ 4 = c ^ 6) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^4 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_4_7 (a b c : Nat) (h : a ^ 3 + b ^ 4 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^5 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_5_3 (a b c : Nat) (h : a ^ 3 + b ^ 5 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^5 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_5_4 (a b c : Nat) (h : a ^ 3 + b ^ 5 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^5 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_5_5 (a b c : Nat) (h : a ^ 3 + b ^ 5 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^5 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_5_6 (a b c : Nat) (h : a ^ 3 + b ^ 5 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^5 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_5_7 (a b c : Nat) (h : a ^ 3 + b ^ 5 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_6_3 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^3 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 9). -/
theorem filtro_p3_m9_3_6_3 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 3) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 9) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^3 tem 7 ∣ a·b·c (verificado sobre os resíduos mod 7). -/
theorem filtro_p7_m7_3_6_3 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 3) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^3 tem 13 ∣ a·b·c (verificado sobre os resíduos mod 13). -/
theorem filtro_p13_m13_3_6_3 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 3) : 13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c :=
  filtro_correto (m := 13) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_6_4 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^4 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_3_6_4 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 4) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_6_5 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_6_6 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^6 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_3_6_6 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 6) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^6 tem 7 ∣ a·b·c (verificado sobre os resíduos mod 7). -/
theorem filtro_p7_m7_3_6_6 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 6) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^6 tem 13 ∣ a·b·c (verificado sobre os resíduos mod 13). -/
theorem filtro_p13_m13_3_6_6 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 6) : 13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c :=
  filtro_correto (m := 13) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^6 tem 19 ∣ a·b·c (verificado sobre os resíduos mod 19). -/
theorem filtro_p19_m19_3_6_6 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 6) : 19 ∣ a ∨ 19 ∣ b ∨ 19 ∣ c :=
  filtro_correto (m := 19) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^6 tem 43 ∣ a·b·c (verificado sobre os resíduos mod 43). -/
theorem filtro_p43_m43_3_6_6 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 6) : 43 ∣ a ∨ 43 ∣ b ∨ 43 ∣ c :=
  filtro_correto (m := 43) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^6 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_6_7 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^7 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_7_3 (a b c : Nat) (h : a ^ 3 + b ^ 7 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^7 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_7_4 (a b c : Nat) (h : a ^ 3 + b ^ 7 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^7 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_7_5 (a b c : Nat) (h : a ^ 3 + b ^ 7 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^7 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_7_6 (a b c : Nat) (h : a ^ 3 + b ^ 7 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^3 + b^7 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_3_7_7 (a b c : Nat) (h : a ^ 3 + b ^ 7 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_4_3 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_4_4 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^4 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_4_4_4 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 4) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^4 tem 5 ∣ a·b·c (verificado sobre os resíduos mod 5). -/
theorem filtro_p5_m5_4_4_4 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 4) : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  filtro_correto (m := 5) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^4 tem 13 ∣ a·b·c (verificado sobre os resíduos mod 13). -/
theorem filtro_p13_m13_4_4_4 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 4) : 13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c :=
  filtro_correto (m := 13) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^4 tem 17 ∣ a·b·c (verificado sobre os resíduos mod 17). -/
theorem filtro_p17_m17_4_4_4 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 4) : 17 ∣ a ∨ 17 ∣ b ∨ 17 ∣ c :=
  filtro_correto (m := 17) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^4 tem 41 ∣ a·b·c (verificado sobre os resíduos mod 41). -/
theorem filtro_p41_m41_4_4_4 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 4) : 41 ∣ a ∨ 41 ∣ b ∨ 41 ∣ c :=
  filtro_correto (m := 41) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_4_5 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_4_6 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^6 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_4_4_6 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 6) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^6 tem 5 ∣ a·b·c (verificado sobre os resíduos mod 5). -/
theorem filtro_p5_m5_4_4_6 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 6) : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  filtro_correto (m := 5) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^4 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_4_7 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^5 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_5_3 (a b c : Nat) (h : a ^ 4 + b ^ 5 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^5 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_5_4 (a b c : Nat) (h : a ^ 4 + b ^ 5 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^5 = c^4 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_4_5_4 (a b c : Nat) (h : a ^ 4 + b ^ 5 = c ^ 4) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^5 = c^4 tem 5 ∣ a·b·c (verificado sobre os resíduos mod 5). -/
theorem filtro_p5_m5_4_5_4 (a b c : Nat) (h : a ^ 4 + b ^ 5 = c ^ 4) : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  filtro_correto (m := 5) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^5 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_5_5 (a b c : Nat) (h : a ^ 4 + b ^ 5 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^5 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_5_6 (a b c : Nat) (h : a ^ 4 + b ^ 5 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^5 = c^6 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_4_5_6 (a b c : Nat) (h : a ^ 4 + b ^ 5 = c ^ 6) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^5 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_5_7 (a b c : Nat) (h : a ^ 4 + b ^ 5 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_6_3 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^3 tem 7 ∣ a·b·c (verificado sobre os resíduos mod 7). -/
theorem filtro_p7_m7_4_6_3 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 3) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_6_4 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^4 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_4_6_4 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 4) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^4 tem 5 ∣ a·b·c (verificado sobre os resíduos mod 5). -/
theorem filtro_p5_m5_4_6_4 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 4) : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  filtro_correto (m := 5) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^4 tem 13 ∣ a·b·c (verificado sobre os resíduos mod 13). -/
theorem filtro_p13_m13_4_6_4 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 4) : 13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c :=
  filtro_correto (m := 13) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_6_5 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_6_6 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^6 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_4_6_6 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 6) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^6 tem 5 ∣ a·b·c (verificado sobre os resíduos mod 5). -/
theorem filtro_p5_m5_4_6_6 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 6) : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  filtro_correto (m := 5) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^6 tem 7 ∣ a·b·c (verificado sobre os resíduos mod 7). -/
theorem filtro_p7_m7_4_6_6 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 6) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^6 tem 13 ∣ a·b·c (verificado sobre os resíduos mod 13). -/
theorem filtro_p13_m13_4_6_6 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 6) : 13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c :=
  filtro_correto (m := 13) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^6 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_6_7 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^7 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_7_3 (a b c : Nat) (h : a ^ 4 + b ^ 7 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^7 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_7_4 (a b c : Nat) (h : a ^ 4 + b ^ 7 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^7 = c^4 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_4_7_4 (a b c : Nat) (h : a ^ 4 + b ^ 7 = c ^ 4) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^7 = c^4 tem 5 ∣ a·b·c (verificado sobre os resíduos mod 5). -/
theorem filtro_p5_m5_4_7_4 (a b c : Nat) (h : a ^ 4 + b ^ 7 = c ^ 4) : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  filtro_correto (m := 5) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^7 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_7_5 (a b c : Nat) (h : a ^ 4 + b ^ 7 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^7 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_7_6 (a b c : Nat) (h : a ^ 4 + b ^ 7 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^7 = c^6 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_4_7_6 (a b c : Nat) (h : a ^ 4 + b ^ 7 = c ^ 6) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^4 + b^7 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_4_7_7 (a b c : Nat) (h : a ^ 4 + b ^ 7 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^5 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_5_3 (a b c : Nat) (h : a ^ 5 + b ^ 5 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^5 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_5_4 (a b c : Nat) (h : a ^ 5 + b ^ 5 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^5 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_5_5 (a b c : Nat) (h : a ^ 5 + b ^ 5 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^5 = c^5 tem 5 ∣ a·b·c (verificado sobre os resíduos mod 25). -/
theorem filtro_p5_m25_5_5_5 (a b c : Nat) (h : a ^ 5 + b ^ 5 = c ^ 5) : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  filtro_correto (m := 25) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^5 = c^5 tem 11 ∣ a·b·c (verificado sobre os resíduos mod 11). -/
theorem filtro_p11_m11_5_5_5 (a b c : Nat) (h : a ^ 5 + b ^ 5 = c ^ 5) : 11 ∣ a ∨ 11 ∣ b ∨ 11 ∣ c :=
  filtro_correto (m := 11) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^5 = c^5 tem 41 ∣ a·b·c (verificado sobre os resíduos mod 41). -/
theorem filtro_p41_m41_5_5_5 (a b c : Nat) (h : a ^ 5 + b ^ 5 = c ^ 5) : 41 ∣ a ∨ 41 ∣ b ∨ 41 ∣ c :=
  filtro_correto (m := 41) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^5 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_5_6 (a b c : Nat) (h : a ^ 5 + b ^ 5 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^5 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_5_7 (a b c : Nat) (h : a ^ 5 + b ^ 5 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^6 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_6_3 (a b c : Nat) (h : a ^ 5 + b ^ 6 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^6 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_6_4 (a b c : Nat) (h : a ^ 5 + b ^ 6 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^6 = c^4 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_5_6_4 (a b c : Nat) (h : a ^ 5 + b ^ 6 = c ^ 4) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^6 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_6_5 (a b c : Nat) (h : a ^ 5 + b ^ 6 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^6 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_6_6 (a b c : Nat) (h : a ^ 5 + b ^ 6 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^6 = c^6 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_5_6_6 (a b c : Nat) (h : a ^ 5 + b ^ 6 = c ^ 6) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^6 = c^6 tem 7 ∣ a·b·c (verificado sobre os resíduos mod 7). -/
theorem filtro_p7_m7_5_6_6 (a b c : Nat) (h : a ^ 5 + b ^ 6 = c ^ 6) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^6 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_6_7 (a b c : Nat) (h : a ^ 5 + b ^ 6 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^7 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_7_3 (a b c : Nat) (h : a ^ 5 + b ^ 7 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^7 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_7_4 (a b c : Nat) (h : a ^ 5 + b ^ 7 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^7 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_7_5 (a b c : Nat) (h : a ^ 5 + b ^ 7 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^7 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_7_6 (a b c : Nat) (h : a ^ 5 + b ^ 7 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^5 + b^7 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_5_7_7 (a b c : Nat) (h : a ^ 5 + b ^ 7 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_6_6_3 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^3 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 9). -/
theorem filtro_p3_m9_6_6_3 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 3) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 9) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^3 tem 7 ∣ a·b·c (verificado sobre os resíduos mod 7). -/
theorem filtro_p7_m7_6_6_3 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 3) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^3 tem 13 ∣ a·b·c (verificado sobre os resíduos mod 13). -/
theorem filtro_p13_m13_6_6_3 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 3) : 13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c :=
  filtro_correto (m := 13) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_6_6_4 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^4 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_6_6_4 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 4) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^4 tem 5 ∣ a·b·c (verificado sobre os resíduos mod 5). -/
theorem filtro_p5_m5_6_6_4 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 4) : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  filtro_correto (m := 5) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^4 tem 13 ∣ a·b·c (verificado sobre os resíduos mod 13). -/
theorem filtro_p13_m13_6_6_4 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 4) : 13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c :=
  filtro_correto (m := 13) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^4 tem 19 ∣ a·b·c (verificado sobre os resíduos mod 19). -/
theorem filtro_p19_m19_6_6_4 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 4) : 19 ∣ a ∨ 19 ∣ b ∨ 19 ∣ c :=
  filtro_correto (m := 19) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_6_6_5 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_6_6_6 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^6 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_6_6_6 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 6) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^6 tem 5 ∣ a·b·c (verificado sobre os resíduos mod 5). -/
theorem filtro_p5_m5_6_6_6 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 6) : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  filtro_correto (m := 5) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^6 tem 7 ∣ a·b·c (verificado sobre os resíduos mod 7). -/
theorem filtro_p7_m7_6_6_6 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 6) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^6 tem 13 ∣ a·b·c (verificado sobre os resíduos mod 13). -/
theorem filtro_p13_m13_6_6_6 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 6) : 13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c :=
  filtro_correto (m := 13) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^6 tem 19 ∣ a·b·c (verificado sobre os resíduos mod 19). -/
theorem filtro_p19_m19_6_6_6 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 6) : 19 ∣ a ∨ 19 ∣ b ∨ 19 ∣ c :=
  filtro_correto (m := 19) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^6 tem 43 ∣ a·b·c (verificado sobre os resíduos mod 43). -/
theorem filtro_p43_m43_6_6_6 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 6) : 43 ∣ a ∨ 43 ∣ b ∨ 43 ∣ c :=
  filtro_correto (m := 43) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^6 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_6_6_7 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^7 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_6_7_3 (a b c : Nat) (h : a ^ 6 + b ^ 7 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^7 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_6_7_4 (a b c : Nat) (h : a ^ 6 + b ^ 7 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^7 = c^4 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_6_7_4 (a b c : Nat) (h : a ^ 6 + b ^ 7 = c ^ 4) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^7 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_6_7_5 (a b c : Nat) (h : a ^ 6 + b ^ 7 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^7 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_6_7_6 (a b c : Nat) (h : a ^ 6 + b ^ 7 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^7 = c^6 tem 3 ∣ a·b·c (verificado sobre os resíduos mod 3). -/
theorem filtro_p3_m3_6_7_6 (a b c : Nat) (h : a ^ 6 + b ^ 7 = c ^ 6) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 3) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^7 = c^6 tem 7 ∣ a·b·c (verificado sobre os resíduos mod 7). -/
theorem filtro_p7_m7_6_7_6 (a b c : Nat) (h : a ^ 6 + b ^ 7 = c ^ 6) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^6 + b^7 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_6_7_7 (a b c : Nat) (h : a ^ 6 + b ^ 7 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^7 + b^7 = c^3 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_7_7_3 (a b c : Nat) (h : a ^ 7 + b ^ 7 = c ^ 3) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^7 + b^7 = c^4 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_7_7_4 (a b c : Nat) (h : a ^ 7 + b ^ 7 = c ^ 4) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^7 + b^7 = c^5 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_7_7_5 (a b c : Nat) (h : a ^ 7 + b ^ 7 = c ^ 5) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^7 + b^7 = c^6 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_7_7_6 (a b c : Nat) (h : a ^ 7 + b ^ 7 = c ^ 6) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^7 + b^7 = c^7 tem 2 ∣ a·b·c (verificado sobre os resíduos mod 2). -/
theorem filtro_p2_m2_7_7_7 (a b c : Nat) (h : a ^ 7 + b ^ 7 = c ^ 7) : 2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c :=
  filtro_correto (m := 2) (by decide) (by decide) (by decide +kernel) a b c h

/-- Toda solução de a^7 + b^7 = c^7 tem 29 ∣ a·b·c (verificado sobre os resíduos mod 29). -/
theorem filtro_p29_m29_7_7_7 (a b c : Nat) (h : a ^ 7 + b ^ 7 = c ^ 7) : 29 ∣ a ∨ 29 ∣ b ∨ 29 ∣ c :=
  filtro_correto (m := 29) (by decide) (by decide) (by decide +kernel) a b c h

/-- Propagação: todos os primos certificados para a assinatura (3,3,3). -/
theorem assinatura_3_3_3 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 3) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c) ∧ (13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c) :=
  ⟨filtro_p2_m2_3_3_3 a b c h, filtro_p3_m9_3_3_3 a b c h, filtro_p7_m7_3_3_3 a b c h, filtro_p13_m13_3_3_3 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (3,3,6). -/
theorem assinatura_3_3_6 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 6) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c) ∧ (13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c) :=
  ⟨filtro_p2_m2_3_3_6 a b c h, filtro_p3_m9_3_3_6 a b c h, filtro_p7_m7_3_3_6 a b c h, filtro_p13_m13_3_3_6 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (3,4,4). -/
theorem assinatura_3_4_4 (a b c : Nat) (h : a ^ 3 + b ^ 4 = c ^ 4) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) :=
  ⟨filtro_p2_m2_3_4_4 a b c h, filtro_p3_m3_3_4_4 a b c h, filtro_p5_m5_3_4_4 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (3,4,6). -/
theorem assinatura_3_4_6 (a b c : Nat) (h : a ^ 3 + b ^ 4 = c ^ 6) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) :=
  ⟨filtro_p2_m2_3_4_6 a b c h, filtro_p3_m3_3_4_6 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (3,6,3). -/
theorem assinatura_3_6_3 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 3) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c) ∧ (13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c) :=
  ⟨filtro_p2_m2_3_6_3 a b c h, filtro_p3_m9_3_6_3 a b c h, filtro_p7_m7_3_6_3 a b c h, filtro_p13_m13_3_6_3 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (3,6,4). -/
theorem assinatura_3_6_4 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 4) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) :=
  ⟨filtro_p2_m2_3_6_4 a b c h, filtro_p3_m3_3_6_4 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (3,6,6). -/
theorem assinatura_3_6_6 (a b c : Nat) (h : a ^ 3 + b ^ 6 = c ^ 6) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c) ∧ (13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c) ∧ (19 ∣ a ∨ 19 ∣ b ∨ 19 ∣ c) ∧ (43 ∣ a ∨ 43 ∣ b ∨ 43 ∣ c) :=
  ⟨filtro_p2_m2_3_6_6 a b c h, filtro_p3_m3_3_6_6 a b c h, filtro_p7_m7_3_6_6 a b c h, filtro_p13_m13_3_6_6 a b c h, filtro_p19_m19_3_6_6 a b c h, filtro_p43_m43_3_6_6 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (4,4,4). -/
theorem assinatura_4_4_4 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 4) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) ∧ (13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c) ∧ (17 ∣ a ∨ 17 ∣ b ∨ 17 ∣ c) ∧ (41 ∣ a ∨ 41 ∣ b ∨ 41 ∣ c) :=
  ⟨filtro_p2_m2_4_4_4 a b c h, filtro_p3_m3_4_4_4 a b c h, filtro_p5_m5_4_4_4 a b c h, filtro_p13_m13_4_4_4 a b c h, filtro_p17_m17_4_4_4 a b c h, filtro_p41_m41_4_4_4 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (4,4,6). -/
theorem assinatura_4_4_6 (a b c : Nat) (h : a ^ 4 + b ^ 4 = c ^ 6) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) :=
  ⟨filtro_p2_m2_4_4_6 a b c h, filtro_p3_m3_4_4_6 a b c h, filtro_p5_m5_4_4_6 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (4,5,4). -/
theorem assinatura_4_5_4 (a b c : Nat) (h : a ^ 4 + b ^ 5 = c ^ 4) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) :=
  ⟨filtro_p2_m2_4_5_4 a b c h, filtro_p3_m3_4_5_4 a b c h, filtro_p5_m5_4_5_4 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (4,5,6). -/
theorem assinatura_4_5_6 (a b c : Nat) (h : a ^ 4 + b ^ 5 = c ^ 6) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) :=
  ⟨filtro_p2_m2_4_5_6 a b c h, filtro_p3_m3_4_5_6 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (4,6,3). -/
theorem assinatura_4_6_3 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 3) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c) :=
  ⟨filtro_p2_m2_4_6_3 a b c h, filtro_p7_m7_4_6_3 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (4,6,4). -/
theorem assinatura_4_6_4 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 4) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) ∧ (13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c) :=
  ⟨filtro_p2_m2_4_6_4 a b c h, filtro_p3_m3_4_6_4 a b c h, filtro_p5_m5_4_6_4 a b c h, filtro_p13_m13_4_6_4 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (4,6,6). -/
theorem assinatura_4_6_6 (a b c : Nat) (h : a ^ 4 + b ^ 6 = c ^ 6) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) ∧ (7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c) ∧ (13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c) :=
  ⟨filtro_p2_m2_4_6_6 a b c h, filtro_p3_m3_4_6_6 a b c h, filtro_p5_m5_4_6_6 a b c h, filtro_p7_m7_4_6_6 a b c h, filtro_p13_m13_4_6_6 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (4,7,4). -/
theorem assinatura_4_7_4 (a b c : Nat) (h : a ^ 4 + b ^ 7 = c ^ 4) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) :=
  ⟨filtro_p2_m2_4_7_4 a b c h, filtro_p3_m3_4_7_4 a b c h, filtro_p5_m5_4_7_4 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (4,7,6). -/
theorem assinatura_4_7_6 (a b c : Nat) (h : a ^ 4 + b ^ 7 = c ^ 6) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) :=
  ⟨filtro_p2_m2_4_7_6 a b c h, filtro_p3_m3_4_7_6 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (5,5,5). -/
theorem assinatura_5_5_5 (a b c : Nat) (h : a ^ 5 + b ^ 5 = c ^ 5) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) ∧ (11 ∣ a ∨ 11 ∣ b ∨ 11 ∣ c) ∧ (41 ∣ a ∨ 41 ∣ b ∨ 41 ∣ c) :=
  ⟨filtro_p2_m2_5_5_5 a b c h, filtro_p5_m25_5_5_5 a b c h, filtro_p11_m11_5_5_5 a b c h, filtro_p41_m41_5_5_5 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (5,6,4). -/
theorem assinatura_5_6_4 (a b c : Nat) (h : a ^ 5 + b ^ 6 = c ^ 4) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) :=
  ⟨filtro_p2_m2_5_6_4 a b c h, filtro_p3_m3_5_6_4 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (5,6,6). -/
theorem assinatura_5_6_6 (a b c : Nat) (h : a ^ 5 + b ^ 6 = c ^ 6) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c) :=
  ⟨filtro_p2_m2_5_6_6 a b c h, filtro_p3_m3_5_6_6 a b c h, filtro_p7_m7_5_6_6 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (6,6,3). -/
theorem assinatura_6_6_3 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 3) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c) ∧ (13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c) :=
  ⟨filtro_p2_m2_6_6_3 a b c h, filtro_p3_m9_6_6_3 a b c h, filtro_p7_m7_6_6_3 a b c h, filtro_p13_m13_6_6_3 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (6,6,4). -/
theorem assinatura_6_6_4 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 4) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) ∧ (13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c) ∧ (19 ∣ a ∨ 19 ∣ b ∨ 19 ∣ c) :=
  ⟨filtro_p2_m2_6_6_4 a b c h, filtro_p3_m3_6_6_4 a b c h, filtro_p5_m5_6_6_4 a b c h, filtro_p13_m13_6_6_4 a b c h, filtro_p19_m19_6_6_4 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (6,6,6). -/
theorem assinatura_6_6_6 (a b c : Nat) (h : a ^ 6 + b ^ 6 = c ^ 6) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) ∧ (7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c) ∧ (13 ∣ a ∨ 13 ∣ b ∨ 13 ∣ c) ∧ (19 ∣ a ∨ 19 ∣ b ∨ 19 ∣ c) ∧ (43 ∣ a ∨ 43 ∣ b ∨ 43 ∣ c) :=
  ⟨filtro_p2_m2_6_6_6 a b c h, filtro_p3_m3_6_6_6 a b c h, filtro_p5_m5_6_6_6 a b c h, filtro_p7_m7_6_6_6 a b c h, filtro_p13_m13_6_6_6 a b c h, filtro_p19_m19_6_6_6 a b c h, filtro_p43_m43_6_6_6 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (6,7,4). -/
theorem assinatura_6_7_4 (a b c : Nat) (h : a ^ 6 + b ^ 7 = c ^ 4) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) :=
  ⟨filtro_p2_m2_6_7_4 a b c h, filtro_p3_m3_6_7_4 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (6,7,6). -/
theorem assinatura_6_7_6 (a b c : Nat) (h : a ^ 6 + b ^ 7 = c ^ 6) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) ∧ (7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c) :=
  ⟨filtro_p2_m2_6_7_6 a b c h, filtro_p3_m3_6_7_6 a b c h, filtro_p7_m7_6_7_6 a b c h⟩

/-- Propagação: todos os primos certificados para a assinatura (7,7,7). -/
theorem assinatura_7_7_7 (a b c : Nat) (h : a ^ 7 + b ^ 7 = c ^ 7) :
    (2 ∣ a ∨ 2 ∣ b ∨ 2 ∣ c) ∧ (29 ∣ a ∨ 29 ∣ b ∨ 29 ∣ c) :=
  ⟨filtro_p2_m2_7_7_7 a b c h, filtro_p29_m29_7_7_7 a b c h⟩

end ATK.SGD

#print axioms ATK.SGD.filtro_p2_m2_3_3_3
#print axioms ATK.SGD.filtro_p3_m9_3_3_3
#print axioms ATK.SGD.filtro_p7_m7_3_3_3
#print axioms ATK.SGD.filtro_p13_m13_3_3_3
#print axioms ATK.SGD.filtro_p2_m2_3_3_4
#print axioms ATK.SGD.filtro_p2_m2_3_3_5
#print axioms ATK.SGD.filtro_p2_m2_3_3_6
#print axioms ATK.SGD.filtro_p3_m9_3_3_6
#print axioms ATK.SGD.filtro_p7_m7_3_3_6
#print axioms ATK.SGD.filtro_p13_m13_3_3_6
#print axioms ATK.SGD.filtro_p2_m2_3_3_7
#print axioms ATK.SGD.filtro_p2_m2_3_4_3
#print axioms ATK.SGD.filtro_p2_m2_3_4_4
#print axioms ATK.SGD.filtro_p3_m3_3_4_4
#print axioms ATK.SGD.filtro_p5_m5_3_4_4
#print axioms ATK.SGD.filtro_p2_m2_3_4_5
#print axioms ATK.SGD.filtro_p2_m2_3_4_6
#print axioms ATK.SGD.filtro_p3_m3_3_4_6
#print axioms ATK.SGD.filtro_p2_m2_3_4_7
#print axioms ATK.SGD.filtro_p2_m2_3_5_3
#print axioms ATK.SGD.filtro_p2_m2_3_5_4
#print axioms ATK.SGD.filtro_p2_m2_3_5_5
#print axioms ATK.SGD.filtro_p2_m2_3_5_6
#print axioms ATK.SGD.filtro_p2_m2_3_5_7
#print axioms ATK.SGD.filtro_p2_m2_3_6_3
#print axioms ATK.SGD.filtro_p3_m9_3_6_3
#print axioms ATK.SGD.filtro_p7_m7_3_6_3
#print axioms ATK.SGD.filtro_p13_m13_3_6_3
#print axioms ATK.SGD.filtro_p2_m2_3_6_4
#print axioms ATK.SGD.filtro_p3_m3_3_6_4
#print axioms ATK.SGD.filtro_p2_m2_3_6_5
#print axioms ATK.SGD.filtro_p2_m2_3_6_6
#print axioms ATK.SGD.filtro_p3_m3_3_6_6
#print axioms ATK.SGD.filtro_p7_m7_3_6_6
#print axioms ATK.SGD.filtro_p13_m13_3_6_6
#print axioms ATK.SGD.filtro_p19_m19_3_6_6
#print axioms ATK.SGD.filtro_p43_m43_3_6_6
#print axioms ATK.SGD.filtro_p2_m2_3_6_7
#print axioms ATK.SGD.filtro_p2_m2_3_7_3
#print axioms ATK.SGD.filtro_p2_m2_3_7_4
#print axioms ATK.SGD.filtro_p2_m2_3_7_5
#print axioms ATK.SGD.filtro_p2_m2_3_7_6
#print axioms ATK.SGD.filtro_p2_m2_3_7_7
#print axioms ATK.SGD.filtro_p2_m2_4_4_3
#print axioms ATK.SGD.filtro_p2_m2_4_4_4
#print axioms ATK.SGD.filtro_p3_m3_4_4_4
#print axioms ATK.SGD.filtro_p5_m5_4_4_4
#print axioms ATK.SGD.filtro_p13_m13_4_4_4
#print axioms ATK.SGD.filtro_p17_m17_4_4_4
#print axioms ATK.SGD.filtro_p41_m41_4_4_4
#print axioms ATK.SGD.filtro_p2_m2_4_4_5
#print axioms ATK.SGD.filtro_p2_m2_4_4_6
#print axioms ATK.SGD.filtro_p3_m3_4_4_6
#print axioms ATK.SGD.filtro_p5_m5_4_4_6
#print axioms ATK.SGD.filtro_p2_m2_4_4_7
#print axioms ATK.SGD.filtro_p2_m2_4_5_3
#print axioms ATK.SGD.filtro_p2_m2_4_5_4
#print axioms ATK.SGD.filtro_p3_m3_4_5_4
#print axioms ATK.SGD.filtro_p5_m5_4_5_4
#print axioms ATK.SGD.filtro_p2_m2_4_5_5
#print axioms ATK.SGD.filtro_p2_m2_4_5_6
#print axioms ATK.SGD.filtro_p3_m3_4_5_6
#print axioms ATK.SGD.filtro_p2_m2_4_5_7
#print axioms ATK.SGD.filtro_p2_m2_4_6_3
#print axioms ATK.SGD.filtro_p7_m7_4_6_3
#print axioms ATK.SGD.filtro_p2_m2_4_6_4
#print axioms ATK.SGD.filtro_p3_m3_4_6_4
#print axioms ATK.SGD.filtro_p5_m5_4_6_4
#print axioms ATK.SGD.filtro_p13_m13_4_6_4
#print axioms ATK.SGD.filtro_p2_m2_4_6_5
#print axioms ATK.SGD.filtro_p2_m2_4_6_6
#print axioms ATK.SGD.filtro_p3_m3_4_6_6
#print axioms ATK.SGD.filtro_p5_m5_4_6_6
#print axioms ATK.SGD.filtro_p7_m7_4_6_6
#print axioms ATK.SGD.filtro_p13_m13_4_6_6
#print axioms ATK.SGD.filtro_p2_m2_4_6_7
#print axioms ATK.SGD.filtro_p2_m2_4_7_3
#print axioms ATK.SGD.filtro_p2_m2_4_7_4
#print axioms ATK.SGD.filtro_p3_m3_4_7_4
#print axioms ATK.SGD.filtro_p5_m5_4_7_4
#print axioms ATK.SGD.filtro_p2_m2_4_7_5
#print axioms ATK.SGD.filtro_p2_m2_4_7_6
#print axioms ATK.SGD.filtro_p3_m3_4_7_6
#print axioms ATK.SGD.filtro_p2_m2_4_7_7
#print axioms ATK.SGD.filtro_p2_m2_5_5_3
#print axioms ATK.SGD.filtro_p2_m2_5_5_4
#print axioms ATK.SGD.filtro_p2_m2_5_5_5
#print axioms ATK.SGD.filtro_p5_m25_5_5_5
#print axioms ATK.SGD.filtro_p11_m11_5_5_5
#print axioms ATK.SGD.filtro_p41_m41_5_5_5
#print axioms ATK.SGD.filtro_p2_m2_5_5_6
#print axioms ATK.SGD.filtro_p2_m2_5_5_7
#print axioms ATK.SGD.filtro_p2_m2_5_6_3
#print axioms ATK.SGD.filtro_p2_m2_5_6_4
#print axioms ATK.SGD.filtro_p3_m3_5_6_4
#print axioms ATK.SGD.filtro_p2_m2_5_6_5
#print axioms ATK.SGD.filtro_p2_m2_5_6_6
#print axioms ATK.SGD.filtro_p3_m3_5_6_6
#print axioms ATK.SGD.filtro_p7_m7_5_6_6
#print axioms ATK.SGD.filtro_p2_m2_5_6_7
#print axioms ATK.SGD.filtro_p2_m2_5_7_3
#print axioms ATK.SGD.filtro_p2_m2_5_7_4
#print axioms ATK.SGD.filtro_p2_m2_5_7_5
#print axioms ATK.SGD.filtro_p2_m2_5_7_6
#print axioms ATK.SGD.filtro_p2_m2_5_7_7
#print axioms ATK.SGD.filtro_p2_m2_6_6_3
#print axioms ATK.SGD.filtro_p3_m9_6_6_3
#print axioms ATK.SGD.filtro_p7_m7_6_6_3
#print axioms ATK.SGD.filtro_p13_m13_6_6_3
#print axioms ATK.SGD.filtro_p2_m2_6_6_4
#print axioms ATK.SGD.filtro_p3_m3_6_6_4
#print axioms ATK.SGD.filtro_p5_m5_6_6_4
#print axioms ATK.SGD.filtro_p13_m13_6_6_4
#print axioms ATK.SGD.filtro_p19_m19_6_6_4
#print axioms ATK.SGD.filtro_p2_m2_6_6_5
#print axioms ATK.SGD.filtro_p2_m2_6_6_6
#print axioms ATK.SGD.filtro_p3_m3_6_6_6
#print axioms ATK.SGD.filtro_p5_m5_6_6_6
#print axioms ATK.SGD.filtro_p7_m7_6_6_6
#print axioms ATK.SGD.filtro_p13_m13_6_6_6
#print axioms ATK.SGD.filtro_p19_m19_6_6_6
#print axioms ATK.SGD.filtro_p43_m43_6_6_6
#print axioms ATK.SGD.filtro_p2_m2_6_6_7
#print axioms ATK.SGD.filtro_p2_m2_6_7_3
#print axioms ATK.SGD.filtro_p2_m2_6_7_4
#print axioms ATK.SGD.filtro_p3_m3_6_7_4
#print axioms ATK.SGD.filtro_p2_m2_6_7_5
#print axioms ATK.SGD.filtro_p2_m2_6_7_6
#print axioms ATK.SGD.filtro_p3_m3_6_7_6
#print axioms ATK.SGD.filtro_p7_m7_6_7_6
#print axioms ATK.SGD.filtro_p2_m2_6_7_7
#print axioms ATK.SGD.filtro_p2_m2_7_7_3
#print axioms ATK.SGD.filtro_p2_m2_7_7_4
#print axioms ATK.SGD.filtro_p2_m2_7_7_5
#print axioms ATK.SGD.filtro_p2_m2_7_7_6
#print axioms ATK.SGD.filtro_p2_m2_7_7_7
#print axioms ATK.SGD.filtro_p29_m29_7_7_7
#print axioms ATK.SGD.assinatura_3_3_3
#print axioms ATK.SGD.assinatura_3_3_6
#print axioms ATK.SGD.assinatura_3_4_4
#print axioms ATK.SGD.assinatura_3_4_6
#print axioms ATK.SGD.assinatura_3_6_3
#print axioms ATK.SGD.assinatura_3_6_4
#print axioms ATK.SGD.assinatura_3_6_6
#print axioms ATK.SGD.assinatura_4_4_4
#print axioms ATK.SGD.assinatura_4_4_6
#print axioms ATK.SGD.assinatura_4_5_4
#print axioms ATK.SGD.assinatura_4_5_6
#print axioms ATK.SGD.assinatura_4_6_3
#print axioms ATK.SGD.assinatura_4_6_4
#print axioms ATK.SGD.assinatura_4_6_6
#print axioms ATK.SGD.assinatura_4_7_4
#print axioms ATK.SGD.assinatura_4_7_6
#print axioms ATK.SGD.assinatura_5_5_5
#print axioms ATK.SGD.assinatura_5_6_4
#print axioms ATK.SGD.assinatura_5_6_6
#print axioms ATK.SGD.assinatura_6_6_3
#print axioms ATK.SGD.assinatura_6_6_4
#print axioms ATK.SGD.assinatura_6_6_6
#print axioms ATK.SGD.assinatura_6_7_4
#print axioms ATK.SGD.assinatura_6_7_6
#print axioms ATK.SGD.assinatura_7_7_7
