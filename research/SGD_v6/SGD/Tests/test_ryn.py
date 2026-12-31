import unittest
from fractions import Fraction as F
from SGD.Problems.specialized_ryn import (
    rational, gram_compression, rh_tail_gram, rh_tail_energy, rh_residual_integral,
    FiniteSpectralMeasure, SpectralMode, ns_spectral_decomposition,
    ns_high_frequency_counterexample, ns_scalar_blowup_counterexample,
)

class ExactInputs(unittest.TestCase):
    def test_reject_float_bool(self):
        for value in (0.5, True):
            with self.assertRaises((TypeError, ValueError)):
                rational(value)
        self.assertEqual(rational("2/3"), F(2,3))

class Riemann(unittest.TestCase):
    def test_psd_schur(self):
        r = gram_compression([[2,1],[1,2]],[1,1],1)
        self.assertEqual(r["coefficients"], [F(1,3), F(1,3)])
        self.assertEqual(r["defect"], F(1,3))
        self.assertEqual(r["steps"][1]["pivot"], F(3,2))
        self.assertEqual(r["steps"][1]["loss"], F(1,6))
    def test_singular_and_bad(self):
        self.assertEqual(gram_compression([[1,1],[1,1]],[1,1],1)["defect"],0)
        with self.assertRaises(ValueError): gram_compression([[0,1],[1,0]],[0,0],1)
        with self.assertRaises(ValueError): gram_compression([[1]],[2],1)
    def test_tail_exact(self):
        self.assertEqual(rh_tail_gram([1,2],2),[[F(1,2),F(1,4)],[F(1,4),F(1,8)]])
        self.assertEqual(rh_tail_energy([1,2],[1,-2],2),0)
    def test_piecewise_integral(self):
        r=rh_residual_integral([1],[1],F(1,2),1)
        # residual 2-1/t on (1/2,1), integral 3-4 log 2
        self.assertEqual(r["rational_part"],F(3))
        self.assertEqual(r["logs"],[(F(-4),F(2))])
        self.assertEqual(r["tail_above_upper"],F(1))
        self.assertEqual(r["missing_below_lower_bound"],F(2))
    def test_piecewise_multiple_breaks(self):
        r=rh_residual_integral([1,2],[1,0],F(1,3),2)
        self.assertEqual(r["breakpoints"],[F(1,3),F(1,2),F(1),F(2)])
        self.assertEqual(r["tail_above_upper"],F(1,2))

class YangMills(unittest.TestCase):
    def test_gap_mass_q(self):
        s=FiniteSpectralMeasure([(0,1),(F(1,4),1),(2,5),(2,0)])
        self.assertEqual(s.full_gap(),0)
        self.assertEqual(s.excitation_gap(),F(1,4))
        self.assertEqual(s.mass_below(1,excluded_zero=True),F(1))
        self.assertFalse(s.check_gap(1,excluded_zero=True)["holds"])
        witness=s.find_negative_q(1,scale=3,excluded_zero=True)
        self.assertLess(witness["q"],0)
        self.assertEqual(s.qk(1,witness["k"],3,True),witness["q"])
    def test_gapped_and_empty(self):
        s=FiniteSpectralMeasure([(2,3),(4,1)])
        self.assertEqual(s.full_gap(),2)
        self.assertEqual(s.mass_below(2),0)
        self.assertTrue(s.check_gap(2)["holds"])
        self.assertEqual(s.find_negative_q(2,5)["status"],"NO_MASS_BELOW")
        self.assertIsNone(FiniteSpectralMeasure([(0,0)]).full_gap())
        with self.assertRaises(ValueError): FiniteSpectralMeasure([(1,-1)])

class NavierStokes(unittest.TestCase):
    def test_decomposition(self):
        r=ns_spectral_decomposition([SpectralMode(1,(1,0,0),2),SpectralMode(3,(0,1,0),1)])
        self.assertEqual(r["energy"],3)
        self.assertEqual(r["critical_moment"],5)
        self.assertEqual(r["enstrophy"],11)
        self.assertEqual(r["radial_variance"],8)
        self.assertEqual(r["angular_axial_variance"],4)
        self.assertEqual(r["angular_vector_variance"],4)
    def test_counterexamples(self):
        r=ns_high_frequency_counterexample(100)
        self.assertEqual(r["energy"],F(1,100))
        self.assertEqual(r["enstrophy"],100)
        self.assertEqual(r["critical_moment"],1)
        self.assertEqual(r["angular_axial_variance"],0)
        s=ns_scalar_blowup_counterexample(F(1,100))
        self.assertEqual(s["energy_balance_residual"],0)
        self.assertEqual(s["interpolation_residual"],0)
        self.assertEqual(s["enstrophy"],100)
        self.assertEqual(s["scope"],"SCALAR_MODEL_NOT_PDE")
    def test_reject_bad_dir(self):
        with self.assertRaises(ValueError): SpectralMode(1,(1,1,0),1)


class AdditionalExactChecks(unittest.TestCase):
    def test_origin_not_fabricated_direction(self):
        r=ns_spectral_decomposition([SpectralMode(0,(1,0,0),7),SpectralMode(1,(0,1,0),1)])
        self.assertEqual(r["origin_mass_direction_excluded"],7)
        self.assertEqual(r["directional_mass"],1)
        self.assertEqual(r["angular_vector_variance"],0)
    def test_finite_gram_crosscheck(self):
        import random
        rng=random.Random(123)
        for n in range(5):
            for _ in range(20):
                vectors=[[F(rng.randint(-4,4),rng.randint(1,5)) for _ in range(4)] for _ in range(n)]
                target=[F(rng.randint(-4,4),rng.randint(1,5)) for _ in range(4)]
                def dot(v,w):return sum((a*b for a,b in zip(v,w)),F(0))
                G=[[dot(v,w) for w in vectors] for v in vectors]
                b=[dot(v,target) for v in vectors]
                r=gram_compression(G,b,dot(target,target))
                residual=[t-sum((ci*vi[j] for ci,vi in zip(r["coefficients"],vectors)),F(0))
                          for j,t in enumerate(target)]
                self.assertEqual(r["defect"],dot(residual,residual))
    def test_qk_search_limit_is_not_gap(self):
        s=FiniteSpectralMeasure([(F(1,1000),F(1,1000000)),(2,1000)])
        w=s.find_negative_q(1,scale=3,max_k=0)
        self.assertEqual(w["status"],"SEARCH_LIMIT_WITH_MASS_BELOW")
        self.assertFalse(s.check_gap(1)["holds"])

if __name__=="__main__": unittest.main()
