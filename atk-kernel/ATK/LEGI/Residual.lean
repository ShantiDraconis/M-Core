import ATK.LEGI.Integral
-- Serve a: BSD O6/B6 (postos), BSD O7 (camadas de Sha), NS O3 (transferências), Hodge B5/O5, YM O8, Beal — coordenadas residuais; sem baixa.
namespace ATK.LEGI

theorem rank_coordinates (a b : ℝ) :
    encode (⟨a^2,a*b,b^2,a*b⟩ : Quad ℝ) =
      ⟨(a-b)^2,(a-b)*(a+b),(a-b)*(a+b),(a+b)^2⟩ := by
  simp only [encode, Quad.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem layers (x y q l : ℝ) :
    encode (⟨l+q+y+x,l+q+y,l+q,l⟩ : Quad ℝ) =
      ⟨x+q,x+2*y+q,x-q,4*l+3*q+2*y+x⟩ := by
  simp only [encode, Quad.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem transfer (a b c d : ℝ) (h : a+b+c+d=0) :
    encode (⟨a,b,c,d⟩ : Quad ℝ) =
      ⟨2*(a+c),2*(a+b),2*(a+d),0⟩ := by
  simp only [encode, Quad.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem hodge_coordinates (p q c : ℝ) :
    encode (⟨p+q+2*c,p+q-2*c,p,q⟩ : Quad ℝ) =
      ⟨4*c+p-q,p+q,4*c-p+q,3*p+3*q⟩ := by
  simp only [encode, Quad.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem beal_coordinates (x y : ℝ) :
    encode (⟨x,x+y,y,0⟩ : Quad ℝ) = ⟨0,2*x,-2*y,2*(x+y)⟩ := by
  simp only [encode, Quad.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem spectral_polynomial (x : ℝ) :
    encode (⟨x,x^2,x^3,x^4⟩ : Quad ℝ) =
      ⟨x*(1-x)*(1+x^2),x*(1-x)*(1+x)^2,
        x*(1-x)^2*(1+x),x*(1+x)*(1+x^2)⟩ := by
  simp only [encode, Quad.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end ATK.LEGI
