import ATK.LEGI.Residual
namespace ATK.LEGI
theorem integer_defect (a b : ℤ) (h : (a-b)^2 < 1) : a = b := by
  by_contra hn
  have hne : a-b ≠ 0 := sub_ne_zero.mpr hn
  have hp : a-b ≤ -1 ∨ 1 ≤ a-b := by omega
  rcases hp with hp | hp
  · nlinarith
  · nlinarith

theorem persistent_layers (l : ℝ) :
    encode (⟨l,l,l,l⟩ : Quad ℝ) = ⟨0,0,0,4*l⟩ := by
  simp only [encode, Quad.mk.injEq]
  constructor <;> try constructor <;> try constructor <;> ring
end ATK.LEGI
