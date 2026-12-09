import tempfile
import unittest
from pathlib import Path
import engine


class EngineTests(unittest.TestCase):
    def setUp(self):
        self.valid = '\n'.join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in engine.NAMES)

    def test_valid(self):
        self.assertEqual(len(engine.axioms(self.valid)), 5)

    def test_sorry(self):
        with self.assertRaises(RuntimeError):
            engine.axioms(self.valid.replace('Quot.sound', 'sorryAx'))

    def test_unknown_axiom(self):
        with self.assertRaises(RuntimeError):
            engine.axioms(self.valid.replace('Quot.sound', 'evil'))

    def test_missing(self):
        with self.assertRaises(RuntimeError):
            engine.axioms(self.valid.split('\n', 1)[1])

    def test_duplicate(self):
        with self.assertRaises(RuntimeError):
            engine.axioms(self.valid + '\n' + self.valid)

    def test_fingerprint(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)
            (p / 'src/Lib').mkdir(parents=True)
            source = p / 'src/Lib/A.lean'
            source.write_text('def a := 1')
            for f in engine.PIN_FILES:
                (p / f).write_text('pin')
            before = engine.fingerprint(p)
            source.write_text('def a := 2')
            self.assertNotEqual(before, engine.fingerprint(p))

    def test_atomic_checkpoint(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / 'state/report.json'
            engine.atomic_json(p, {'ok': True})
            self.assertTrue(p.is_file())
            self.assertFalse(p.with_suffix('.tmp').exists())


if __name__ == '__main__':
    unittest.main()
