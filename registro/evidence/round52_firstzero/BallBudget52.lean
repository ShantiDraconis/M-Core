import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace ClayRiemannProof.CertifiedZeros.FirstZero
def dl : ℚ := 1 / 10 ^ 5
def rr : ℚ := 1 / 10 ^ 6
end ClayRiemannProof.CertifiedZeros.FirstZero

namespace ClayRiemannProof.CertifiedZeros.LargerBall
open FirstZero

-- Exact original numerical certificate, copied from the historical source.
def CondicaoGeral (B r1 r2 R : ℝ) : Prop :=
  (23 / 10 ^ 9 : ℝ) / ((dl : ℚ) : ℝ) + B / r1 / r2 * (((dl : ℚ) : ℝ) + R) ≤ (78329 / 100000 : ℝ) / 2

def RadiusParams (B R : ℝ) : Prop :=
  ∃ r1 r2 : ℝ, 0 < r1 ∧ 0 < r2 ∧ R + r1 + r2 ≤ 2/5 ∧ CondicaoGeral B r1 r2 R

theorem balanced_best {B R r1 r2 : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (h1 : 0 < r1) (h2 : 0 < r2) (hs : R+r1+r2 ≤ 2/5)
    (hc : CondicaoGeral B r1 r2 R) :
    CondicaoGeral B ((2/5-R)/2) ((2/5-R)/2) R := by
  let a : ℝ := (2/5-R)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hsum : r1+r2 ≤ 2*a := by dsimp [a]; linarith
  have hm : r1*r2 ≤ a*a := by
    have hsq : (r1+r2)^2 ≤ (2*a)^2 := by
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]; exact hsum)
    nlinarith [sq_nonneg (r1-r2)]
  have hdiv : B/(a*a) ≤ B/(r1*r2) :=
    div_le_div_of_nonneg_left hB (mul_pos h1 h2) hm
  have hdiv2 : B/a/a ≤ B/r1/r2 := by simpa only [div_div] using hdiv
  have hδ : 0 ≤ ((dl : ℚ) : ℝ) + R := by norm_num [dl]; linarith
  unfold CondicaoGeral at hc ⊢
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hdiv2 hδ)).trans hc

theorem balanced_iff {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) :
    RadiusParams B R ↔
    R < 2/5 ∧ CondicaoGeral B ((2/5-R)/2) ((2/5-R)/2) R := by
  constructor
  · rintro ⟨r1,r2,h1,h2,hs,hc⟩
    exact ⟨by linarith,balanced_best hB hR h1 h2 hs hc⟩
  · rintro ⟨h,hc⟩
    exact ⟨_,_,by linarith,by linarith,by linarith,hc⟩

theorem radius_B1 : RadiusParams 1 (7229 / 500000 : ℝ) := by
  refine ⟨(2/5-7229/500000)/2,(2/5-7229/500000)/2,?_⟩
  norm_num [CondicaoGeral, dl]

theorem radius_B764 : RadiusParams (191/25) (251/125000) := by
  refine ⟨(2/5-251/125000)/2,(2/5-251/125000)/2,?_⟩
  norm_num [CondicaoGeral, dl]

theorem radius_B240 : RadiusParams 240 (5487/100000000) := by
  refine ⟨(2/5-5487/100000000)/2,(2/5-5487/100000000)/2,?_⟩
  norm_num [CondicaoGeral, dl]

theorem no_radius_B1_next : ¬ RadiusParams 1 (14459/1000000) := by
  rw [balanced_iff (by norm_num) (by norm_num)]
  norm_num [CondicaoGeral, dl]

theorem no_radius_B764_next : ¬ RadiusParams (191/25) (2009/1000000) := by
  rw [balanced_iff (by norm_num) (by norm_num)]
  norm_num [CondicaoGeral, dl]

theorem no_radius_B240_next : ¬ RadiusParams 240 (5488/100000000) := by
  rw [balanced_iff (by norm_num) (by norm_num)]
  norm_num [CondicaoGeral, dl]

end ClayRiemannProof.CertifiedZeros.LargerBall
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.balanced_best
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.balanced_iff
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.radius_B1
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.radius_B764
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.radius_B240
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.no_radius_B1_next
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.no_radius_B764_next
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.no_radius_B240_next
namespace ClayRiemannProof.CertifiedZeros.LargerBall
open FirstZero

theorem radius_antitone {B R S : ℝ} (hB : 0 ≤ B) (hRS : R ≤ S) :
    RadiusParams B S → RadiusParams B R := by
  rintro ⟨r1,r2,h1,h2,hs,hc⟩
  refine ⟨r1,r2,h1,h2,by linarith,?_⟩
  unfold CondicaoGeral at hc ⊢
  have hcoef : 0 ≤ B/r1/r2 := div_nonneg (div_nonneg hB h1.le) h2.le
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hRS) hcoef)).trans hc

theorem upper_B1 {R : ℝ} (hR : 14459/1000000 ≤ R) : ¬ RadiusParams 1 R :=
  fun h => no_radius_B1_next (radius_antitone (by norm_num) hR h)
theorem upper_B764 {R : ℝ} (hR : 2009/1000000 ≤ R) : ¬ RadiusParams (191/25) R :=
  fun h => no_radius_B764_next (radius_antitone (by norm_num) hR h)
theorem upper_B240 {R : ℝ} (hR : 5488/100000000 ≤ R) : ¬ RadiusParams 240 R :=
  fun h => no_radius_B240_next (radius_antitone (by norm_num) hR h)

end ClayRiemannProof.CertifiedZeros.LargerBall
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.radius_antitone
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.upper_B1
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.upper_B764
#print axioms ClayRiemannProof.CertifiedZeros.LargerBall.upper_B240
