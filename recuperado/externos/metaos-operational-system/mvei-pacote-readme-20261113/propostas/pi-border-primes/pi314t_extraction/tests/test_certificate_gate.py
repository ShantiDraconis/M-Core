import unittest
from pi314t_extraction.certificate_gate import certify, REQUIRED

class TestCertificateGate(unittest.TestCase):
    def test_each_stage_green_only_with_all_required_checks(self):
        for stage, required in REQUIRED.items():
            checks={x:True for x in required}
            c=certify(stage,checks,["fixture"])
            self.assertEqual(c["status"],"GREEN")
            self.assertEqual(c["missing"],[])

    def test_each_required_check_is_a_firewall(self):
        for stage, required in REQUIRED.items():
            for omitted in required:
                checks={x:True for x in required if x != omitted}
                c=certify(stage,checks,[])
                self.assertEqual(c["status"],"RED")
                self.assertIn(omitted,c["missing"])

    def test_false_is_red(self):
        c=certify("K6",{"fractional_total":True,"integer_total":False,"count_sum":True},[])
        self.assertEqual(c["status"],"RED")

if __name__=="__main__": unittest.main()
