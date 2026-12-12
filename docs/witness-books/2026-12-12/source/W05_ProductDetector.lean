import Mathlib

/-!
Cálculo racional no anel de coomologia de ℙ² × ℙ² em grau quatro.
A identificação geométrica com ℚ[a,b]/(a³,b³), e das classes de ciclos com
monômios, é usada no caderno matemático; não é um teorema deste arquivo.
-/
namespace MCore.W05.ProductDetector

@[ext] structure Class4 where
  aa : ℚ
  ab : ℚ
  bb : ℚ

def zero : Class4 := ⟨0, 0, 0⟩

def scale (t : ℚ) (x : Class4) : Class4 := ⟨t*x.aa, t*x.ab, t*x.bb⟩

/-- Coeficientes do produto por a+b na base a²b, ab². -/
def Primitive (x : Class4) : Prop :=
  x.aa + x.ab = 0 ∧ x.ab + x.bb = 0

/-- Coeficiente de a²b² no produto das classes. -/
def pair (x y : Class4) : ℚ :=
  x.aa*y.bb + x.ab*y.ab + x.bb*y.aa

def generator : Class4 := ⟨1, -1, 1⟩

/-- Classe b² de ℙ² × {p}. -/
def surface : Class4 := ⟨0, 0, 1⟩

theorem primitive_coordinates {x : Class4} (h : Primitive x) :
    x = scale x.aa generator := by
  obtain ⟨hab, hbb⟩ := h
  apply Class4.ext
  · simp [scale, generator]
  · change x.ab = x.aa * (-1)
    linarith
  · change x.bb = x.aa * 1
    linarith

theorem detector_value (x : Class4) : pair x surface = x.aa := by
  simp [pair, surface]

theorem detects_every_nonzero_primitive {x : Class4}
    (hp : Primitive x) (hx : x ≠ zero) : pair x surface ≠ 0 := by
  rw [detector_value]
  intro ha
  apply hx
  rw [primitive_coordinates hp, ha]
  apply Class4.ext <;> simp [scale, zero]

theorem generator_norm : pair generator generator = 3 := by
  norm_num [pair, generator]

theorem primitive_norm {x : Class4} (hp : Primitive x) :
    pair x x = 3 * x.aa^2 := by
  obtain ⟨hab, hbb⟩ := hp
  have hb : x.ab = -x.aa := by linarith
  have hc : x.bb = x.aa := by linarith
  unfold pair
  rw [hb, hc]
  ring

/-- A projeção primitiva de b² é g/3, e a correção de Gram restitui x. -/
theorem exact_one_step {x : Class4} (hp : Primitive x) :
    scale (3 * pair x surface) (scale (1 / 3) generator) = x := by
  rw [detector_value]
  calc
    _ = scale x.aa generator := by apply Class4.ext <;> simp [scale, generator] <;> ring
    _ = x := (primitive_coordinates hp).symm

#print axioms detects_every_nonzero_primitive
#print axioms primitive_norm
#print axioms exact_one_step

end MCore.W05.ProductDetector
