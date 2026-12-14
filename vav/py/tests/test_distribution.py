from email.parser import Parser
from importlib.metadata import distribution
from unittest import TestCase


class DistributionTests(TestCase):
    def test_installed_wheel_targets_cpython_310_stable_abi(self):
        wheel = distribution("vav").read_text("WHEEL")
        self.assertIsNotNone(wheel)
        tags = Parser().parsestr(wheel).get_all("Tag", [])
        self.assertTrue(tags, "WHEEL must declare a compatibility tag")
        for tag in tags:
            with self.subTest(tag=tag):
                self.assertRegex(tag, r"^cp310-abi3-[\w.]+$")

    def test_installed_third_party_notice(self):
        package = distribution("vav")
        name = "THIRD-PARTY-NOTICES.txt"
        self.assertTrue(
            {"LICENSE-APACHE", "LICENSE-MIT", name}.issubset(
                package.metadata.get_all("License-File", [])
            )
        )

        notices = [
            path
            for path in package.files or ()
            if path.name == name
            and path.parent.name == "licenses"
            and path.parent.parent.name.endswith(".dist-info")
        ]
        self.assertEqual(len(notices), 1)
        notice = notices[0].read_text(encoding="utf-8")
        self.assertIn("unicode-ident", notice)
        self.assertIn("unicode-normalization", notice)
        self.assertIn("UNICODE LICENSE V3", notice)
        self.assertIn("Copyright © 1991-2023 Unicode, Inc.", notice)

    def test_installed_typing_files(self):
        package = distribution("vav")
        files = {path.as_posix(): path for path in package.files or ()}
        for name in ("vav/py.typed", "vav/_native.pyi"):
            with self.subTest(name=name):
                self.assertIn(name, files)
                files[name].read_text(encoding="utf-8")
