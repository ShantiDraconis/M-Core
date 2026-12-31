import ATK.LEGI.Spectral
-- Estrutura auxiliar da LEGI-QC: não serve a nenhuma folha nem subelo; sem baixa.
namespace ATK.LEGI
theorem interference (a b c : ℝ) :
    a^2+b^2+2*a*b*(2*c^2-1) = (a-b)^2+4*a*b*c^2 := by ring

theorem anisotropy_four (a b c d : ℝ) :
    (a-(a+b+c+d)/4)^2+(b-(a+b+c+d)/4)^2+
    (c-(a+b+c+d)/4)^2+(d-(a+b+c+d)/4)^2 =
    a^2+b^2+c^2+d^2-(a+b+c+d)^2/4 := by ring

def associator {R : Type*} [Sub R] (mul : R → R → R) (x y z : R) :=
    mul (mul x y) z - mul x (mul y z)

theorem associator_zero_iff {R : Type*} [AddGroup R] (mul : R → R → R) :
    (∀ x y z, associator mul x y z = 0) ↔
    (∀ x y z, mul (mul x y) z = mul x (mul y z)) := by
  simp only [associator, sub_eq_zero]
end ATK.LEGI
