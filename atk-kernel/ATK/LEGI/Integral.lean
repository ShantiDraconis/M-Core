import Mathlib
-- Serve a: todas as 11 folhas, só como coordenada (transformação de Hadamard e inversa); estrutura auxiliar, sem baixa.

namespace ATK.LEGI
structure Quad (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

def encode {R : Type*} [CommRing R] (x : Quad R) : Quad R :=
  ⟨x.a-x.b+x.c-x.d, x.a+x.b-x.c-x.d,
   x.a-x.b-x.c+x.d, x.a+x.b+x.c+x.d⟩

def decodeNumerator {R : Type*} [CommRing R] (x : Quad R) : Quad R :=
  ⟨x.a+x.b+x.c+x.d, -x.a+x.b-x.c+x.d,
   x.a-x.b-x.c+x.d, -x.a-x.b+x.c+x.d⟩

theorem recovery {R : Type*} [CommRing R] (x : Quad R) :
    decodeNumerator (encode x) = ⟨4*x.a,4*x.b,4*x.c,4*x.d⟩ := by
  rcases x with ⟨a,b,c,d⟩
  simp only [encode, decodeNumerator, Quad.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem energy {R : Type*} [CommRing R] (x : Quad R) :
    (encode x).a^2+(encode x).b^2+(encode x).c^2+(encode x).d^2 =
    4*(x.a^2+x.b^2+x.c^2+x.d^2) := by
  simp only [encode]
  ring

def invert {R : Type*} (x : Quad R) : Quad R := ⟨x.b,x.a,x.c,x.d⟩
theorem invert_twice {R : Type*} (x : Quad R) : invert (invert x) = x := by
  cases x
  rfl

def genetic {R : Type*} (g : Quad R → Quad R) (x : Quad R) :=
  invert (g (invert x))

theorem genetic_cancel {R : Type*} (g : Quad R → Quad R) (x : Quad R) :
    genetic g (genetic g x) = invert (g (g (invert x))) := by
  simp only [genetic, invert_twice]
end ATK.LEGI
