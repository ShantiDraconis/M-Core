import ATK.LEGI.Integral
-- Serve a: subelo de fidelidade (Hodge B5, YM B7): transporte fiel e obstrução por projeção não injetiva; sem baixa.
namespace ATK.LEGI
theorem encode_injective : Function.Injective (encode (R := ℝ)) := by
  intro x y h
  have hh := congrArg decodeNumerator h
  rw [recovery, recovery] at hh
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,i⟩
  simp only [Quad.mk.injEq] at hh ⊢
  rcases hh with ⟨h1,h2,h3,h4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem faithful_transport {X Y : Type*} (f : X → Y)
    (P : X → Prop) (Q : Y → Prop)
    (h : ∀ x, P x ↔ Q (f x)) :
    (∀ x, P x) ↔ (∀ x, Q (f x)) := by
  exact ⟨fun hp x => (h x).mp (hp x), fun hq x => (h x).mpr (hq x)⟩

theorem projection_obstruction {X Y : Type*} (f : X → Y)
    (P : X → Prop) (x y : X) (he : f x = f y)
    (hx : P x) (hy : ¬ P y) :
    ¬ ∃ Q : Y → Prop, ∀ z, P z ↔ Q (f z) := by
  rintro ⟨Q,hQ⟩
  apply hy
  apply (hQ y).mpr
  rw [← he]
  exact (hQ x).mp hx
end ATK.LEGI
