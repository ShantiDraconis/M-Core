import json
import sqlite3
import tempfile
import unittest
from pathlib import Path
from final_root_catalog import build, normalize, walk

class CatalogTests(unittest.TestCase):
    def test_normalization(self):
        self.assertEqual(normalize("Demonstração, LEAN"), "demonstracao lean")
    def test_pointer(self):
        self.assertEqual(list(walk({"a/b~": ["proof"]})), [("/a~1b~0/0", "proof")])
    def test_build_and_rebuild(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            docs = root / "docs"
            docs.mkdir()
            (docs / "FINAL_ROOT_TAXONOMY_175.json").write_text(json.dumps({"categories":[{"id":"K001","name":"teoremas"},{"id":"K002","name":"Lean"}]}))
            (docs / "FINAL_ROOT_RECOVERY_INDEX.json").write_text(json.dumps({"path":"sample.json","missing":"absent.json"}))
            (docs / "sample.json").write_text(json.dumps({"statement":"teoremas Lean"}))
            (docs / "SHANTIDRACONIS_GLOBAL_COORDINATION.json").write_text("{}")
            db = root / "test.sqlite"
            first = build(root, db)
            second = build(root, db)
            self.assertEqual(first, second)
            self.assertEqual(first["counts"], {"K001":1,"K002":1})
            self.assertIn("absent.json", first["missing_paths"])
            self.assertIsNone(first["FINAL_ROOT"])
            self.assertFalse(first["complete"])
            with sqlite3.connect(db) as conn:
                self.assertEqual(conn.execute("SELECT DISTINCT status FROM catalog").fetchall(), [("lexical_candidate_unverified",)])
if __name__ == "__main__":
    unittest.main()
