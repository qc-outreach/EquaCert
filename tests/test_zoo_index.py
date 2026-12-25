"""Protect the distinction between original presentations and examples."""
import json
import unittest.mock
import unittest

from scripts import zoo_index as zoo


class ZooIndex(unittest.TestCase):
    def setUp(self):
        self.catalogue = json.loads((zoo.DOCS / "zoo-families.json").read_text(encoding="utf-8"))
        self.claims = json.loads((zoo.DOCS / "zoo-proofs.json").read_text(encoding="utf-8"))

    def test_pilot_cannot_count_as_full_result(self):
        item = next(c for c in self.claims if c["kind"] == "pilot")
        item["result"] = "mixedtoffoli"
        with self.assertRaisesRegex(ValueError, "cannot certify"):
            zoo.validate(self.catalogue, [item])

    def test_wrong_result_family(self):
        item = next(c for c in self.claims if c["result"] == "selinger")
        item["family"] = "qutrit"
        with self.assertRaisesRegex(ValueError, "Wrong family/result"):
            zoo.validate(self.catalogue, [item])

    def test_invalid_anchor(self):
        item = dict(self.claims[0]["agda"])
        item["url"] = item["url"].split("#")[0] + "#L1"
        with unittest.mock.patch.object(zoo, "pinned", return_value=(
                zoo.ROOT / item["url"].split("/blob/")[1].split("/", 1)[1].split("#")[0]).read_bytes()):
            with self.assertRaisesRegex(ValueError, "Wrong theorem anchor"):
                zoo.verify_link(item, "agda")


if __name__ == "__main__":
    unittest.main()
