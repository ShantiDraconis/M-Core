import unittest
from itertools import product
from run_family import run

class NativeCNFSupport(unittest.TestCase):
    def analyze(self,n,cnf,budget=16):
        return run({'family':'PNP','input':{'n_variables':n,'cnf':cnf,'max_variables':budget}})['result']
    def test_sparse_variable_domain(self):
        r=self.analyze(70,[[[2,True],[63,False]]],2)
        self.assertEqual(r['active_variables'],[2,63])
        self.assertEqual(r['minimum_bound'],64)
        self.assertEqual(r['enumerated_assignments'],4)
        self.assertEqual(r['satisfying_count'],3*2**68)
        self.assertEqual(r['free_assignments_per_active'],2**68)
        self.assertFalse(r['terminal_discharge'])
    def test_empty_cnf_and_empty_clause(self):
        self.assertEqual(self.analyze(60,[],0)['satisfying_count'],2**60)
        self.assertEqual(self.analyze(60,[[]],0)['satisfying_count'],0)
    def test_exact_against_full_enumeration(self):
        for n in range(1,6):
            for cnf in [[],[[]],[[[n-1,True]],[[0,False]]],[[[0,True],[0,False]]],[[[n-1,False],[0,True]],[[0,False]]]]:
                expected=sum(all(any(v[i]==b for i,b in c) for c in cnf) for v in product((False,True),repeat=n))
                r=self.analyze(n,cnf)
                self.assertEqual(r['satisfying_count'],expected)
                self.assertEqual(r['clause_count'],len(cnf))
                if expected:
                    self.assertTrue(all(any(r['witness'][i]==b for i,b in c) for c in cnf))
    def test_guard(self):
        for cnf in [[[[3,True]]],[[[-1,False]]],[[[0,1]]]]:
            with self.assertRaises(ValueError): self.analyze(3,cnf)
        with self.assertRaises(ValueError): self.analyze(3,[[[0,True],[1,False]]],1)
