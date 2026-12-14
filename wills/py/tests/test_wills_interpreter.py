import importlib.util
import subprocess
import sys
import unittest
from textwrap import dedent

SUBINTERP_MOD = (
    "_interpreters"
    if importlib.util.find_spec("_interpreters") is not None
    else "_xxsubinterpreters"
    if importlib.util.find_spec("_xxsubinterpreters") is not None
    else None
)


@unittest.skipUnless(
    SUBINTERP_MOD is not None,
    "requires CPython's subinterpreter test module",
)
class InterpreterTests(unittest.TestCase):
    def test_subinterpreter_imports_leave_main_imports_available(self):
        script = dedent(
            f"""
            from importlib import import_module, metadata
            import sys
            import {SUBINTERP_MOD} as interpreters

            distribution = metadata.distribution("wills")
            package_root = str(distribution.locate_file(""))

            rejection = '''
            from importlib import import_module
            import sys

            sys.path.insert(0, package_root)
            try:
                import_module("wills._native")
            except ImportError as error:
                if "main CPython interpreter" not in str(error):
                    raise
            else:
                raise AssertionError("native import succeeded in a subinterpreter")
            '''

            def reject_subinterpreter_import():
                interpreter = interpreters.create()
                try:
                    interpreters.run_string(
                        interpreter, rejection, shared={{"package_root": package_root}}
                    )
                finally:
                    interpreters.destroy(interpreter)

            reject_subinterpreter_import()
            native = import_module("wills._native")
            del sys.modules["wills._native"]
            reimported = import_module("wills._native")
            assert reimported is not native
            assert reimported.Workspace is native.Workspace
            reject_subinterpreter_import()
            """
        )
        result = subprocess.run(
            [sys.executable, "-I", "-B", "-c", script],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
