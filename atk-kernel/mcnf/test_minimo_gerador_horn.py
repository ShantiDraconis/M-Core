#!/usr/bin/env python3
"""Independent small-system tests for the exact finite minimum routine."""
import itertools
import random
import unittest
from minimo_gerador_horn import minimum


def slow(facts, rules, seeds):
    have = set(facts) | set(seeds)
    while True:
        new = have | {r['conclusion'] for r in rules if set(r['premises']) <= have}
        if new == have:
            return have
        have = new


def brute(facts, rules, candidates, targets):
    for k in range(len(candidates) + 1):
        winners = [list(s) for s in itertools.combinations(sorted(candidates), k)
                   if set(targets) <= slow(facts, rules, s)]
        if winners:
            return k, winners
    return None, []


class MinimumTests(unittest.TestCase):
    def test_joint_premises(self):
        r = [{'premises': ['a','b'], 'conclusion':'c','reference':'a ∧ b → c'}]
        self.assertEqual(minimum([],r,['a','b','c'],['a','b','c'])['minimum'],2)

    def test_cycle_not_closed(self):
        r = [{'premises':['a'],'conclusion':'b','reference':'a → b'},
             {'premises':['b'],'conclusion':'a','reference':'b → a'}]
        self.assertEqual(minimum([],r,['a','b'],['a','b'])['minimum'],1)
        self.assertEqual(minimum([],r,[],['a','b'])['status'],'UNREACHABLE')

    def test_shared_producer(self):
        r = [{'premises':['a'],'conclusion':'b','reference':'a → b'},
             {'premises':['a'],'conclusion':'c','reference':'a → c'}]
        self.assertEqual(minimum([],r,['a','b','c'],['b','c'])['minimum'],1)

    def test_random_exhaustive(self):
        rng=random.Random(20261230)
        atoms=list('abcdef')
        for _ in range(100):
            rules=[{'premises':rng.sample(atoms,rng.randrange(4)),
                    'conclusion':rng.choice(atoms),'reference':'test'}
                   for _ in range(10)]
            facts=rng.sample(atoms,rng.randrange(3))
            candidates=rng.sample(atoms,rng.randrange(7))
            targets=rng.sample(atoms,rng.randrange(7))
            a=minimum(facts,rules,candidates,targets)
            expected,winners=brute(facts,rules,candidates,targets)
            if expected is None:
                self.assertEqual(a['status'],'UNREACHABLE')
            else:
                self.assertEqual(a['minimum'],expected)
                self.assertEqual(sorted(a['minimum_sets']),sorted(winners))


if __name__=='__main__':
    unittest.main()
