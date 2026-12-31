import ATK.LEGI.Integral
-- Estrutura auxiliar da LEGI-QC: não serve a nenhuma folha nem subelo; sem baixa.
namespace ATK.LEGI
structure ProductParams where
  alpha : ℝ
  beta : ℝ
  gamma : ℝ
  delta : ℝ
  epsilon : ℝ
  eta : ℝ
  theta : ℝ
  kappa : ℝ
  lam : ℝ

def product (p : ProductParams) (x y : Quad ℝ) : Quad ℝ :=
  ⟨x.a*y.a+p.alpha*x.b*y.b+p.beta*x.c*y.c+p.gamma*x.d*y.d,
   x.a*y.b+x.b*y.a+p.delta*x.c*y.d+p.epsilon*x.d*y.c,
   x.a*y.c+x.c*y.a+p.eta*x.b*y.d+p.theta*x.d*y.b,
   x.a*y.d+x.d*y.a+p.kappa*x.b*y.c+p.lam*x.c*y.b⟩

theorem product_residual (p : ProductParams) :
    (product p ⟨0,2,8,18⟩ ⟨0,3,5,11⟩).a =
      6*p.alpha+40*p.beta+198*p.gamma := by
  simp [product]
  <;> ring

def evolve (a b c d : ℝ) (x : Quad ℝ) : Quad ℝ :=
  ⟨x.a+a*x.b*x.c,x.b+b*x.c*x.d,x.c+c*x.d*x.b,x.d+d*x.a*x.b⟩

theorem two_step (a b c d : ℝ) :
    (evolve a b c d (evolve a b c d ⟨0,2,8,18⟩)).a =
      a*(32+72*c+1152*b+5184*b*c) := by
  simp [evolve]
  <;> ring

theorem singular_parameter (a c d : ℝ) (ha : a ≠ 0) :
    (evolve a (-1/72) c d (evolve a (-1/72) c d ⟨0,2,8,18⟩)).a ≠ 0 := by
  rw [two_step]
  have h : (32+72*c+1152*(-1/72:ℝ)+5184*(-1/72:ℝ)*c) = 16 := by ring
  rw [h]
  exact mul_ne_zero ha (by norm_num)

end ATK.LEGI
