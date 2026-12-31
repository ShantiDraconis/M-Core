/-!
# SGD · núcleo do motor de filtros diofantinos (só Lean core)

`checkFiltro m p x y z` percorre todos os resíduos `a, b, c < m`. `filtro_correto` transforma
`checkFiltro … = true` (verificado pelo kernel) em um teorema sobre **todos** os naturais:
toda solução de `a^x + b^y = c^z` tem `p ∣ a ∨ p ∣ b ∨ p ∣ c`, se `p ∣ m`.
-/
namespace SGD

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

-- teste: cubos módulo 7 e 9
theorem teste_7 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 3) : 7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  filtro_correto (m := 7) (by decide) (by decide) (by decide) a b c h
theorem teste_9 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 3) : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c :=
  filtro_correto (m := 9) (by decide) (by decide) (by decide) a b c h
theorem teste_kernel_37 (a b c : Nat) (h : a ^ 3 + b ^ 3 = c ^ 3) : 37 ∣ a ∨ 37 ∣ b ∨ 37 ∣ c :=
  filtro_correto (m := 37) (by decide) (by decide) (by decide +kernel) a b c h

end SGD
#print axioms SGD.filtro_correto
#print axioms SGD.teste_9
#print axioms SGD.teste_kernel_37
