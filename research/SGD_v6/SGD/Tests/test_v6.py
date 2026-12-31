import unittest
from fractions import Fraction as F
from SGD.Engines.semantic_kernel import TypedValue, TypedZero, Domain
from SGD.Engines.number_genesis import rational_state
from SGD.Engines.object_genesis import basis_vectors
from SGD.Engines.parameter_engine import solve_affine
from SGD.Engines.operator_genesis import compose, apply
from SGD.Engines.entanglement_engine import intertwines
from SGD.Engines.residual_engine import residual_vector, squared_energy
from SGD.Engines.inequality_engine import psd_principal_minors, column_sum_bound
from SGD.Engines.invariant_engine import linear_invariants
from SGD.Engines.logic_genesis import truth_models
from SGD.Engines.rigid_kernel import validate_numeric
from SGD.Engines.witness_genesis import linear_witness
from SGD.Engines.non_circularity import quotient_certified_equivalences
from SGD.Engines.scheduler import parallel_routes
from SGD.Engines.discovery import Node,Edge,ProofGraph
class V6Tests(unittest.TestCase):
 def test_zeros_do_not_collapse(self):
  z=rational_state(0,origin="cancel",orientation="exact")
  self.assertIsInstance(z,TypedZero)
  self.assertEqual(z.value,F(0));self.assertTrue(validate_numeric(z))
  self.assertEqual(residual_vector([1,-1]),(F(1),F(-1)))
  self.assertEqual(squared_energy([1,-1]),F(2))
 def test_basis_and_operator(self):
  self.assertEqual(basis_vectors(2),((F(1),F(0)),(F(0),F(1))))
  A=((1,2),(0,1));B=((1,0),(3,1))
  self.assertEqual(apply(compose(A,B),(1,2)),apply(A,apply(B,(1,2))))
 def test_parametric_free_not_fixed(self):
  s=solve_affine([[1,1]],[3]);self.assertEqual(s.status,"AFFINE")
  self.assertEqual(len(s.nullspace),1);self.assertEqual(sum(s.particular),F(3))
  self.assertEqual(sum(s.nullspace[0]),F(0))
  self.assertEqual(solve_affine([[1],[1]],[1,2]).status,"INCONSISTENT")
 def test_witness(self):
  w=linear_witness([[2,1],[1,-1]],[3,0]);self.assertEqual(w.point,(F(1),F(1)))
 def test_intertwiner(self):
  A=((2,0),(0,3));B=((3,0),(0,2));T=((0,1),(1,0))
  self.assertTrue(intertwines(T,A,B))
  self.assertFalse(intertwines(((1,0),(0,1)),A,B))
 def test_inequality(self):
  self.assertTrue(psd_principal_minors([[1,F(1,2)],[F(1,2),1]]).valid)
  self.assertFalse(psd_principal_minors([[1,2],[2,1]]).valid)
  self.assertEqual(column_sum_bound([[F(1,4),F(1,8)],[F(1,8),F(1,4)]]),F(3,8))
 def test_discover_conservation(self):
  b=linear_invariants([[0,1],[1,0]])
  self.assertEqual(len(b),1);self.assertEqual(b[0][0],b[0][1])
 def test_logic_models(self):
  self.assertEqual(len(truth_models(2,[(0,1)])),3)
 def test_equivalence_metadata(self):
  q=quotient_certified_equivalences([1,2,3],[(1,2,"a"*40)],[(2,3)])
  self.assertEqual(q.representative[2],1);self.assertEqual(q.edges,((1,3),))
  with self.assertRaises(ValueError):quotient_certified_equivalences([1,2],[(1,2,"")],[])
 def test_parallel_proof_and_refutation(self):
  g=ProofGraph([Node(1,"P1"),Node(2,"P2"),Node(3,"P3")],[Edge(1,2,"M.p","a"*40,"CERTIFIED")])
  r=parallel_routes(g,[(1,2),(1,3)])
  self.assertIsNotNone(r[0]["path"]);self.assertIsNone(r[0]["valuation"])
  self.assertIsNone(r[1]["path"]);self.assertTrue(r[1]["valuation"][1])
