from email.parser import Parser
from importlib.metadata import distribution
from unittest import TestCase


class DistributionTests(TestCase):
    def test_installed_wheel_targets_cpython_310_stable_abi(self):
        wheel = distribution("wills").read_text("WHEEL")
        self.assertIsNotNone(wheel)
        tags = Parser().parsestr(wheel).get_all("Tag", [])
        self.assertTrue(tags, "WHEEL must declare a compatibility tag")
        for tag in tags:
            with self.subTest(tag=tag):
                self.assertRegex(tag, r"^cp310-abi3-[\w.]+$")

    def test_installed_license_files(self):
        package = distribution("wills")
        expected = {"LICENSE-APACHE", "LICENSE-MIT"}
        self.assertTrue(
            expected.issubset(package.metadata.get_all("License-File", []))
        )
        found = {
            path.name
            for path in package.files or ()
            if path.name in expected
            and path.parent.name == "licenses"
            and path.parent.parent.name.endswith(".dist-info")
        }
        self.assertEqual(found, expected)

    def test_installed_typing_files(self):
        package = distribution("wills")
        files = {path.as_posix(): path for path in package.files or ()}
        for name in ("wills/py.typed", "wills/_native.pyi"):
            with self.subTest(name=name):
                self.assertIn(name, files)
                files[name].read_text(encoding="utf-8")

    def test_installed_metadata_uses_python_readme(self):
        package = distribution("wills")
        body = package.metadata.get_payload()
        self.assertIsInstance(body, str)
        self.assertIn("# Wills for Python", body)
        self.assertIn("pip install wills", body)
