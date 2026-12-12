import ATK.OSTransferencia
namespace ATK.Intersections.NSYM
theorem uniform_bound (a : ℝ → ℕ → ℝ) (c M R : ℝ)
    (hc : 0 ≤ c) (hR : 1 ≤ R)
    (ha : ∀ t n, 0 ≤ a t n)
    (hr : ∀ t n, a t n ^ 2 ≤ c * a t (n+1))
    (hb : ∀ t n, a t n ^ 2 ≤ M * R ^ n) :
    ∀ t, a t 0 ≤ c :=
  fun t => ATK.OSTransferencia.contracao_iter hc (ha t) (hr t) hR (hb t)
end ATK.Intersections.NSYM
#print axioms ATK.Intersections.NSYM.uniform_bound
