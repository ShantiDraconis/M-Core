import Mathlib
namespace ATK.ZeroClasses.NewmanZeroTransport

noncomputable def transport (z : ℂ) : ℂ := 1/2 + Complex.I*z/2
noncomputable def inverseTransport (s : ℂ) : ℂ := -2*Complex.I*(s-1/2)

theorem transport_re (z : ℂ) :
    (transport z).re = 1/2 - z.im/2 := by
  simp [transport, Complex.div_re, Complex.mul_re]
  <;> ring

theorem transport_inverse (s : ℂ) :
    transport (inverseTransport s) = s := by
  unfold transport inverseTransport
  calc
    (1:ℂ)/2 + Complex.I * (-2*Complex.I*(s-1/2))/2 =
      (1:ℂ)/2 - Complex.I^2*(s-1/2) := by ring
    _ = s := by rw [Complex.I_sq]; ring

theorem zero_transport (F G : ℂ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ z, F z = c * G (transport z)) :
    (∀ z, F z = 0 → z.im = 0) ↔
    (∀ s, G s = 0 → s.re = 1/2) := by
  constructor
  · intro hf s hs
    have hz : F (inverseTransport s) = 0 := by
      rw [h, transport_inverse, hs, mul_zero]
    have hi := hf _ hz
    have hr := transport_re (inverseTransport s)
    rw [transport_inverse, hi] at hr
    linarith
  · intro hg z hz
    rw [h] at hz
    have hs := hg (transport z) ((mul_eq_zero.mp hz).resolve_left hc)
    rw [transport_re] at hs
    linarith

end ATK.ZeroClasses.NewmanZeroTransport
#print axioms ATK.ZeroClasses.NewmanZeroTransport.zero_transport
