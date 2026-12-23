import json
import runpy
import unittest
from pathlib import Path
from unittest.mock import patch

checker = runpy.run_path(str(Path(__file__).resolve().parents[1] / "check-publications.py"))


class PublicationInventory(unittest.TestCase):
    def setUp(self):
        self.row = json.loads(checker["INDEX"].read_text())["reports"][0]

    def test_report_identity(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            checker["validate"]([self.row, self.row])
        with self.assertRaisesRegex(ValueError, "target"):
            checker["validate"]([dict(self.row, target="../unrelated")])

    def test_missing_package(self):
        with patch.object(Path, "is_file", return_value=False):
            with self.assertRaisesRegex(ValueError, "Missing report"):
                checker["validate"]([self.row])

    def test_multiple_profiles(self):
        a, b = [dict(self.row, id=i, claims=i) for i in (1, 2)]
        output = checker["table"]([a, b])
        self.assertIn("2 reports across 1 crate version**", output)
        self.assertIn("3 recorded claims", output)
        self.assertEqual(output.count(checker["END"]), 1)

    def test_public_membership(self):
        compare = checker["compare_online"]
        with patch.dict(compare.__globals__, fetch=lambda path: "<html></html>"):
            with self.assertRaisesRegex(ValueError, "membership"):
                compare([self.row])
