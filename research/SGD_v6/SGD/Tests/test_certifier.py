import unittest
from SGD.Engines.certification import axiom_audit_ok
class CertifierTests(unittest.TestCase):
    def test_standard_only(self):
        self.assertTrue(axiom_audit_ok("'SGDGenerated.route_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]\n","SGDGenerated.route_1_2"))
    def test_empty_or_other_declaration_fails(self):
        self.assertFalse(axiom_audit_ok("","SGDGenerated.route_1_2"))
        self.assertFalse(axiom_audit_ok("'other' does not depend on any axioms","SGDGenerated.route_1_2"))
    def test_sorry_and_arbitrary_axiom_rejected(self):
        self.assertFalse(axiom_audit_ok("'x' depends on axioms: [sorryAx]","x"))
        self.assertFalse(axiom_audit_ok("'x' depends on axioms: [SomeNewAxiom]","x"))
    def test_axiom_free(self):
        self.assertTrue(axiom_audit_ok("'x' does not depend on any axioms","x"))
