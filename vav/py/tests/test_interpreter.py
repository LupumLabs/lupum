import importlib.util
import os
import shlex
import shutil
import subprocess
import sys
import sysconfig
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from textwrap import dedent


def package_root():
    return Path(importlib.util.find_spec("vav").origin).parent.parent


class InterpreterTests(unittest.TestCase):
    def test_subinterpreter_imports_leave_main_imports_available(self):
        module_name = next(
            (
                name
                for name in ("concurrent.interpreters", "_xxsubinterpreters", "_interpreters")
                if importlib.util.find_spec(name) is not None
            ),
            None,
        )
        if module_name is None:
            self.skipTest("requires a CPython subinterpreter API")

        script = dedent(
            '''
            from importlib import import_module
            import sys

            package_root, module_name = sys.argv[1:]
            sys.path.insert(0, package_root)
            interpreters = import_module(module_name)
            rejection = f"""
            from importlib import import_module
            import sys

            sys.path.insert(0, {package_root!r})
            try:
                import_module("vav._native")
            except ImportError as error:
                message = str(error)
                if (
                    "main CPython interpreter" not in message
                    and "does not support loading in subinterpreters" not in message
                ):
                    raise
            else:
                raise AssertionError("native import succeeded in a subinterpreter")
            """

            def check_rejection():
                interpreter = interpreters.create()
                if module_name == "concurrent.interpreters":
                    try:
                        interpreter.exec(rejection)
                    finally:
                        interpreter.close()
                    return
                try:
                    if module_name == "_xxsubinterpreters":
                        interpreters.run_string(interpreter, rejection, {})
                    else:
                        failure = interpreters.exec(interpreter, rejection)
                        assert failure is None, failure
                finally:
                    interpreters.destroy(interpreter)

            check_rejection()
            native = import_module("vav._native")
            del sys.modules["vav._native"]
            reimported = import_module("vav._native")
            assert reimported.Program is native.Program
            check_rejection()
            assert reimported.Program.parse("fn p() -> ::core::primitive::bool { true }")() is True
            '''
        )
        self.run_checked(
            [sys.executable, "-I", "-B", "-c", script, package_root(), module_name]
        )

    @unittest.skipUnless(os.name == "posix", "requires a POSIX C toolchain")
    def test_import_is_refused_after_cpython_restart(self):
        compiler = shlex.split(os.environ.get("CC", "cc"))
        if not compiler or shutil.which(compiler[0]) is None:
            self.skipTest("requires a C compiler")

        include = Path(sysconfig.get_path("include"))
        if not (include / "Python.h").is_file():
            self.skipTest("requires CPython development headers")

        framework = sysconfig.get_config_var("PYTHONFRAMEWORK")
        if framework:
            library = Path(sys.base_prefix) / framework
            rpath = Path(sysconfig.get_config_var("PYTHONFRAMEWORKPREFIX"))
        else:
            directory = sysconfig.get_config_var("LIBDIR")
            name = sysconfig.get_config_var("LDLIBRARY")
            if not directory or not name or name.endswith(".a"):
                self.skipTest("requires a shared CPython library")
            rpath = Path(directory)
            library = rpath / name
        if not library.is_file():
            self.skipTest("requires a shared CPython library")

        env = None
        if sys.platform == "darwin" and not framework:
            # A relocated CPython can retain an absolute dylib install name.
            env = {**os.environ, "DYLD_LIBRARY_PATH": str(rpath)}

        fixture = Path(__file__).with_name("fixtures") / "restart_cpython.c"
        add_path = f"import sys\nsys.path.insert(0, {str(package_root())!r})\n"
        first_import = add_path + dedent(
            """
            from vav import Program
            assert Program.parse("fn p() -> ::core::primitive::bool { true }")() is True
            """
        )
        restarted_import = add_path + dedent(
            """
            try:
                import vav
            except ImportError as error:
                assert "Vav cannot be imported after CPython finalization" in str(error), error
            else:
                raise AssertionError("import succeeded after CPython finalization")
            """
        )
        with TemporaryDirectory() as directory:
            launcher = Path(directory) / "restart_cpython"
            self.run_checked(
                [
                    *compiler,
                    "-I", include,
                    "-I", sysconfig.get_path("platinclude"),
                    fixture, library,
                    "-Xlinker", "-rpath", "-Xlinker", rpath,
                    "-o", launcher,
                ]
            )
            self.run_checked(
                [launcher, sys.base_prefix, first_import, restarted_import], env=env
            )

    def run_checked(self, command, *, env=None):
        result = subprocess.run(
            command,
            env=env,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
