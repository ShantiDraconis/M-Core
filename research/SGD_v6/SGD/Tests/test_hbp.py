import unittest
from fractions import Fraction as F
from SGD.Problems.hodge import analyze_hodge
from SGD.Problems.bsd import analyze_primary, normalize_selmer
from SGD.Problems.pnp import analyze_circuit, compare_circuits, verify_sat_claim

class HodgeTests(unittest.TestCase):
    def test_fractional_reconstruction(self):
        r=analyze_hodge([["1/2", 1], [1, -1]], [2, 1])
        self.assertEqual(r["status"], "RECONSTRUCTED_IN_SUPPLIED_SPAN")
        self.assertEqual(r["coefficients"], ["2", "1"])
        self.assertEqual(r["rank"], 2)
        self.assertEqual(r["quotient_dimension"], 0)
    def test_exact_separator(self):
        r=analyze_hodge([[1,2,3], [2,4,6]], [0,0,1])
        self.assertEqual(r["status"], "OBSTRUCTION_TO_SUPPLIED_SPAN")
        v=list(map(F,r["separator"]))
        self.assertTrue(all(sum(a*b for a,b in zip(v,c))==0 for c in [[1,2,3],[2,4,6]]))
        self.assertEqual(v[2],1)
        self.assertEqual(r["quotient_dimension"],2)
        self.assertEqual(r["nullity"],1)
    def test_hodge_subspace_quotient(self):
        r=analyze_hodge([[1,0,0]],[0,1,0],hodge_basis=[[1,0,0],[0,1,0]])
        self.assertEqual(r["quotient_dimension"],1)
        self.assertEqual(r["ambient_quotient_dimension"],2)
        self.assertEqual(len(r["hodge_coordinate_certificate"]["quotient_functionals"]),1)
        with self.assertRaises(ValueError):
            analyze_hodge([[1,0,0]],[0,0,1],hodge_basis=[[1,0,0],[0,1,0]])
    def test_empty_cycle_family(self):
        self.assertEqual(analyze_hodge([], [0,0])["status"],"RECONSTRUCTED_IN_SUPPLIED_SPAN")
        self.assertEqual(analyze_hodge([], [1,0])["status"],"OBSTRUCTION_TO_SUPPLIED_SPAN")
    def test_zero_ambient(self):
        r=analyze_hodge([[],[]], [])
        self.assertEqual(r["rank"],0)
        self.assertEqual(r["nullity"],2)
    def test_reject_float_and_bad_shapes(self):
        with self.assertRaises(ValueError): analyze_hodge([[0.5]], [1])
        with self.assertRaises(ValueError): analyze_hodge([[1,2]], [1])

class BSDTests(unittest.TestCase):
    def test_dimensions_and_persistent_tail(self):
        r=analyze_primary(3,[9,27,81])
        self.assertEqual(r["exponents"],[0,2,3,4])
        self.assertEqual(r["layer_dimensions"],[2,1,1])
        self.assertEqual(r["exact_multiplicities_below_last_level"],{"1":1,"2":0})
        self.assertEqual(r["unresolved_tail_dimension"],1)
        self.assertEqual(r["status"],"FINITE_PREFIX_PERSISTENT")
        self.assertFalse(r["universal_finitude_proved"])
    def test_stabilization(self):
        r=analyze_primary(2,[4,8,8])
        self.assertEqual(r["status"],"FINITE_PREFIX_STABILIZED")
        self.assertEqual(r["exact_multiplicities_below_last_level"],{"1":1,"2":1})
        self.assertEqual(r["observed_order"],8)
        self.assertFalse(r["universal_finitude_proved"])
    def test_increasing_layers_refute_primary_profile(self):
        r=analyze_primary(2,[2,8])
        self.assertEqual(r["status"],"INCONSISTENT_PRIMARY_PROFILE")
        self.assertEqual(r["violation"]["level"],2)
    def test_normalization(self):
        self.assertEqual(normalize_selmer(2,[16,64,256],[4,8,16]),[4,8,16])
        with self.assertRaises(ValueError): normalize_selmer(2,[8],[3])
    def test_invalid_prime_or_cardinality(self):
        with self.assertRaises(ValueError): analyze_primary(4,[16])
        with self.assertRaises(ValueError): analyze_primary(3,[6])

A={"op":"input","index":0}
B={"op":"input","index":1}
NOT_A={"op":"not","arg":A}
AND={"op":"and","args":[A,B]}
OR={"op":"or","args":[A,B]}

class PNPTests(unittest.TestCase):
    def test_exact_sat_count(self):
        r=analyze_circuit(OR,2)
        self.assertEqual(r["satisfying_count"],3)
        self.assertEqual(r["rejecting_count"],1)
        self.assertEqual(r["truth_table"],[False,True,True,True])
        self.assertEqual(r["status"],"FINITE_SAT_WITNESS")
    def test_native_truth_table_cnf(self):
        from itertools import product
        r=analyze_circuit(AND,2)
        sat=lambda a: all(any(a[i]==sign for i,sign in clause) for clause in r["native_cnf"])
        self.assertEqual([sat(a) for a in product((False,True),repeat=2)],r["truth_table"])
    def test_contradiction(self):
        c={"op":"and","args":[A,NOT_A]}
        r=verify_sat_claim(c,1,True)
        self.assertEqual(r["status"],"FINITE_CLAIM_REFUTED")
        self.assertEqual(r["satisfying_count"],0)
    def test_counterexample(self):
        r=compare_circuits(AND,OR,2)
        self.assertEqual(r["disagreement_count"],2)
        self.assertEqual(r["counterexample"],[False,True])
        self.assertFalse(r["left_value"])
        self.assertTrue(r["right_value"])
    def test_equivalence(self):
        r=compare_circuits(A,{"op":"not","arg":NOT_A},1)
        self.assertEqual(r["status"],"FINITE_EQUIVALENT")
        self.assertIsNone(r["counterexample"])
    def test_exact_domain_guard(self):
        with self.assertRaises(ValueError): analyze_circuit(A,0)
        with self.assertRaises(ValueError): analyze_circuit(A,20,max_variables=10)
        with self.assertRaises(ValueError): analyze_circuit({"op":"const","value":1},0)
    def test_constant_zero_variables(self):
        r=analyze_circuit({"op":"const","value":True},0)
        self.assertEqual(r["total_assignments"],1)
        self.assertEqual(r["satisfying_count"],1)
        self.assertEqual(r["witness"],[])
        self.assertFalse(r["universal_lower_bound_proved"])

class CLITests(unittest.TestCase):
    def test_three_real_dispatches(self):
        from SGD.Problems.hbp_cli import run
        h=run({"family":"Hodge","cycles":[[1]],"target":["3/7"]})
        self.assertEqual(h["coefficients"],["3/7"])
        b=run({"family":"BSD","p":3,"selmer_cardinalities":[27,81],
               "mw_quotient_cardinalities":[3,9]})
        self.assertEqual(b["status"],"FINITE_PREFIX_STABILIZED")
        c=run({"family":"PNP","circuit":AND,"n_variables":2})
        self.assertEqual(c["satisfying_count"],1)
    def test_cli_bad_families(self):
        from SGD.Problems.hbp_cli import run
        with self.assertRaises(ValueError): run({"family":"unknown"})

if __name__=="__main__":
    unittest.main()
