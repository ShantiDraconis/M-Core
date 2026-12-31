import ATK.HodgePolynomialAtlas20261231
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Polynomial.Roots

open MvPolynomial Topology
namespace ATK.HodgePolynomialPrincipalOpen20261231
noncomputable section
variable {ι : Type*}

/-- Exact restriction of a multivariate polynomial to the affine complex line
joining x and y. All coefficients and all cross terms remain in the polynomial. -/
def lineRestriction (p : MvPolynomial ι ℂ) (x y : ι → ℂ) : Polynomial ℂ :=
  p.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i))

theorem lineRestriction_eval (p : MvPolynomial ι ℂ) (x y : ι → ℂ) (t : ℂ) :
    (lineRestriction p x y).eval t = eval (fun i => x i + t * (y i - x i)) p := by
  change Polynomial.evalRingHom t (lineRestriction p x y) = _
  rw [lineRestriction, MvPolynomial.eval₂_comp_left]
  have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
    ext c; simp
  rw [he]
  change eval₂ (RingHom.id ℂ) _ p = eval₂ (RingHom.id ℂ) _ p
  congr 1
  funext i
  change Polynomial.eval t (Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) = _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- The complement of any polynomial hypersurface is path connected when
nonempty, by an affine line avoiding finitely many roots in the complex plane.
This is a proof on the actual polynomial locus, not the imposition of a
connectivity hypothesis. -/
theorem principalOpen_isPathConnected (p : MvPolynomial ι ℂ)
    (hn : {x : ι → ℂ | eval x p ≠ 0}.Nonempty) :
    IsPathConnected {x : ι → ℂ | eval x p ≠ 0} := by
  obtain ⟨x,hx⟩ := hn
  refine ⟨x,hx,?_⟩
  intro y hy
  let q := lineRestriction p x y
  have h0 : q.eval 0 ≠ 0 := by
    change (lineRestriction p x y).eval 0 ≠ 0
    simpa [lineRestriction_eval] using hx
  have h1 : q.eval 1 ≠ 0 := by
    change (lineRestriction p x y).eval 1 ≠ 0
    simpa [lineRestriction_eval] using hy
  have hq : q ≠ 0 := by intro e; exact h0 (by rw [e]; simp)
  have hf := Polynomial.finite_setOfPred_isRoot hq
  have hr : 1 < Module.rank ℝ ℂ := by
    apply Module.one_lt_rank_of_one_lt_finrank
    norm_num [Complex.finrank_real_complex]
  have hc := hf.countable.isPathConnected_compl_of_one_lt_rank hr
  have hj := hc.joinedIn (0 : ℂ) h0 1 h1
  let f : ℂ → (ι → ℂ) := fun t i => x i + t * (y i - x i)
  have hcont : Continuous f := continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
  have hm := hj.map hcont.continuousOn
  have hm' : f '' ({t : ℂ | q.IsRoot t}ᶜ) ⊆ {u : ι → ℂ | eval u p ≠ 0} := by
    rintro u ⟨t,ht,rfl⟩
    change eval (f t) p ≠ 0
    rw [← lineRestriction_eval]
    exact ht
  have h' := hm.mono hm'
  simpa [f] using h'

#print axioms lineRestriction
#print axioms lineRestriction_eval
#print axioms principalOpen_isPathConnected
end
end ATK.HodgePolynomialPrincipalOpen20261231
