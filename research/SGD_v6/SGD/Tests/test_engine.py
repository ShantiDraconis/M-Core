import unittest
from fractions import Fraction
from SGD.Engines.discovery import Node, Edge, ProofGraph, prioritize, discover, emit_lean

def edge(a,b,term="Math.proof",status="CERTIFIED"):
    return Edge(a,b,term,"a"*40,status)
class DiscoveryTests(unittest.TestCase):
    def setUp(self):
        self.nodes=[Node(i,f"P{i}") for i in (1,2,3,4)]
        self.g=ProofGraph(self.nodes,[edge(1,2,"Math.a"),edge(2,3,"Math.b")])
    def test_transitive_discovery(self):
        self.assertEqual([e.term for e in self.g.path(1,3)],["Math.a","Math.b"])
        self.assertIsNone(self.g.path(1,4))
    def test_exact_boolean_separation(self):
        v=self.g.separating_valuation(1,4)
        self.assertEqual(v,{1:True,2:True,3:True,4:False})
        self.assertTrue(all(not v[e.source] or v[e.target] for e in self.g.edges))
        self.assertIsNone(self.g.separating_valuation(1,3))
    def test_candidate_not_admitted(self):
        with self.assertRaises(ValueError): ProofGraph(self.nodes,[edge(1,2,status="LEXICAL_CANDIDATE")])
    def test_cycle_rejected(self):
        with self.assertRaises(ValueError): ProofGraph(self.nodes,[edge(1,2),edge(2,1)])
    def test_certificate_identity_required(self):
        with self.assertRaises(ValueError): ProofGraph(self.nodes,[Edge(1,2,"Math.a","", "CERTIFIED")])
    def test_generate_actual_term(self):
        s=emit_lean(self.g,1,3,["Mathlib"])
        self.assertIn("Math.b (Math.a (h))",s)
        self.assertIn("P1",s)
        self.assertIn("P3",s)
        self.assertIn("#print axioms",s)
        self.assertNotIn("sorry",s)
    def test_no_proof_for_unknown_route(self):
        with self.assertRaises(ValueError):emit_lean(self.g,1,4,[])
    def test_priority_exact(self):
        self.assertIsInstance(prioritize(2,3,4,5,1,2),Fraction)
    def test_discovery_preserves_unresolved(self):
        r=discover(self.g,[(1,3),(1,4)])
        self.assertEqual(r[0]["status"],"TRANSPORT_FOUND_REPLAY_REQUIRED")
        self.assertEqual(r[1]["status"],"NOT_ENTAILED_BY_CURRENT_GRAPH")
        self.assertNotIn("PROVED",r[0]["status"])
if __name__=="__main__":unittest.main()
