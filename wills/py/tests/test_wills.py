import json
import unittest
from pathlib import Path

from wills import Workspace

MERCI_ROOT = Path(__file__).resolve().parents[3] / "merci"


class WillsBindingsTests(unittest.TestCase):
    def test_loads_committed_marcellus_workspace(self):
        ws = Workspace.open(MERCI_ROOT)
        self.assertIn("marcellus", ws.projects())

        ev = ws.load("marcellus", pointer_width=64)
        self.assertEqual(ev.project_id, "marcellus")
        self.assertEqual(ev.pointer_width, 64)
        self.assertTrue(ev.components)
        self.assertTrue(ev.claims)
        self.assertTrue(ev.evidence)

        for eid in ev.evidence:
            st = ev.evidence_status(eid)
            self.assertEqual(st.id, eid)
            self.assertEqual(st.freshness, "current")
            self.assertFalse(st.pending)

        for cid in ev.claims:
            ce = ev.claim_status(cid)
            self.assertEqual(ce.id, cid)
            self.assertIn(
                ce.status,
                {"supported", "suspended", "open", "model only", "unsupported"},
            )
            for sup in ce.supports:
                self.assertIn(sup.kind, {"checked", "via-model", "theorem"})

        for comp in ev.components:
            relied = ev.relied_on(comp)
            self.assertIsInstance(relied, list)

        ev32 = ws.load("marcellus", pointer_width=32)
        self.assertEqual(ev32.pointer_width, 32)
        self.assertIsInstance(ev.blockers(), list)

        cone = ev.cone(ev.claims[0])
        self.assertEqual(cone.claim, ev.claims[0])
        self.assertIn(ev.claims[0], cone.claims)
        self.assertTrue(cone.settled)

        unreached = ev.unreached()
        self.assertFalse(unreached.is_withheld)
        self.assertEqual(ev.unsettled_lean(), [])

    def test_pin_move_impact_detects_changed_files_and_reruns(self):
        ws = Workspace.open(MERCI_ROOT)
        ev = ws.load("marcellus")
        pin = json.loads(ws.pin_json("marcellus"))

        # Unchanged pin produces empty impact.
        unchanged = ev.impact(json.dumps(pin))
        self.assertEqual(unchanged.changed, [])
        self.assertEqual(unchanged.rerun, [])

        # Mutate one tracked file digest and verify impact reports it.
        first_file = next(iter(pin["files"]))
        old_digest = pin["files"][first_file]
        new_digest = ("0" if old_digest[0] != "0" else "1") + old_digest[1:]
        pin["files"][first_file] = new_digest
        report = ev.impact(json.dumps(pin))
        self.assertEqual(len(report.changed), 1)
        self.assertEqual(report.changed[0], (first_file, old_digest, new_digest))

    def test_check_command_quotes_root_and_deduplicates_evidence(self):
        ws = Workspace.open(MERCI_ROOT)
        ev = ws.load("marcellus")
        first = ev.evidence[0]
        cmd = ev.check_command([first, first], root="/tmp/my 'ws'")
        self.assertIn("cargo run --manifest-path ", cmd)
        self.assertTrue(
            cmd.endswith(f"-- --root '/tmp/my '\\''ws'\\''' check marcellus {first}")
        )
        eq_cmd = ev.check_command([first], root="=ls")
        self.assertTrue(eq_cmd.endswith(f"-- --root '=ls' check marcellus {first}"))

    def test_validation_and_error_types(self):
        with self.assertRaises(OSError):
            Workspace.open(MERCI_ROOT / "nonexistent-workspace-dir")

        ws = Workspace.open(MERCI_ROOT)
        with self.assertRaises(TypeError):
            ws.load("marcellus", pointer_width=True)
        with self.assertRaises(ValueError):
            ws.load("marcellus", pointer_width=128)
        with self.assertRaises(ValueError):
            ws.load("../bad")

        ev = ws.load("marcellus")
        with self.assertRaises(KeyError):
            ev.claim_status("NONEXISTENT")
        with self.assertRaises(KeyError):
            ev.evidence_status("nonexistent")
        with self.assertRaises(KeyError):
            ev.relied_on("nonexistent")
        with self.assertRaises(ValueError):
            ev.impact("{not valid json")


if __name__ == "__main__":
    unittest.main()
