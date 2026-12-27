import ATK.Termos
namespace ATK.ResidualObstruction
theorem zero_fixed_point {V : Type*} [AddGroup V] (M : V → V)
    (hM : M 0 = 0) (r b : V) (h : r = M r + b)
    (hr : r = 0) : b = 0 := by
  subst r
  simpa [hM] using h.symm

theorem zero_iff_of_unique_fixed_point {V : Type*} [AddGroup V]
    (M : V → V) (hM : M 0 = 0) (r b : V)
    (h : r = M r + b)
    (hu : ∀ x y : V, x = M x + b → y = M y + b → x = y) :
    r = 0 ↔ b = 0 := by
  constructor
  · exact zero_fixed_point M hM r b h
  · intro hb
    apply hu r 0 h
    simp [hM, hb]

theorem positive_propagation (a x c : ℝ) (ha : 0 < a)
    (hx : 0 < x) (hc : 0 ≤ c) : 0 < a*x+c :=
  add_pos_of_pos_of_nonneg (mul_pos ha hx) hc

#print axioms zero_fixed_point
#print axioms zero_iff_of_unique_fixed_point
#print axioms positive_propagation
end ATK.ResidualObstruction
