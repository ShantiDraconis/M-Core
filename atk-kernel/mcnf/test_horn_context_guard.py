import unittest
from pathlib import Path
from fechamento_equivalencia import has_ambient_binders

class ContextGuardTest(unittest.TestCase):
    def test_actual_explosion(self):
        text=Path('atk-kernel/ATK/Experiments/CoexistenceKernel.lean').read_text()
        self.assertTrue(has_ambient_binders(text,text.index('theorem explosao_rh')))
        self.assertFalse(has_ambient_binders(text,text.index('theorem fde_ambos_satisfazivel')))
    def test_nested(self):
        text='namespace A\nsection Outer\nvariable (P : Prop)\nsection Inner\ninclude h\ntheorem x : P := by trivial\nend Inner\ntheorem y : P := by trivial\nend Outer\ntheorem z : True := trivial\nend A'
        self.assertTrue(has_ambient_binders(text,text.index('theorem x')))
        self.assertTrue(has_ambient_binders(text,text.index('theorem y')))
        self.assertFalse(has_ambient_binders(text,text.index('theorem z')))
    def test_top_level(self):
        text='variable (P : Prop)\nnamespace B\ntheorem t : P := by trivial\nend B\ntheorem u : True := trivial'
        self.assertTrue(has_ambient_binders(text,text.index('theorem t')))
        self.assertTrue(has_ambient_binders(text,text.index('theorem u')))

if __name__=='__main__':unittest.main()
