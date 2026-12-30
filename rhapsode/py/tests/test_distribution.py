"""Exercise the installed package, including its ABI and interpreter boundary."""

import ast
from email.parser import Parser
from importlib import metadata, util
from pathlib import Path
import os
import shutil
import subprocess
import sys
import sysconfig
import textwrap

import pytest

import rhapsode


def test_installed_wheel():
    package = metadata.distribution("rhapsode")
    tags = Parser().parsestr(package.read_text("WHEEL")).get_all("Tag")
    assert tags and all(tag.startswith("cp310-abi3-") for tag in tags)
    folder = f"rhapsode-{package.version}.dist-info/licenses"
    files = {f.as_posix(): f for f in package.files}
    declared = package.metadata.get_all("License-File")
    installed = {Path(name).name: files[f"{folder}/{name}"] for name in declared}
    assert installed.keys() == {"LICENSE-APACHE", "LICENSE-MIT", "THIRD-PARTY-NOTICES.txt"}
    repository = Path(__file__).parents[2]
    # The page on PyPI. The root crate has a README of its own.
    readme = (repository / "py/README.md").read_text(encoding="utf-8")
    assert package.metadata["Description"].strip() == readme.strip()
    for name in ("LICENSE-APACHE", "LICENSE-MIT"):
        assert installed[name].read_text() == (repository / name).read_text()
    notices = installed["THIRD-PARTY-NOTICES.txt"].read_text()
    for name in ("pyo3", "unicode-ident", "UNICODE LICENSE V3", "Rust 1.98.0", "mingw-w64 project"):
        assert name in notices


def test_the_examples_of_the_readme_run():
    readme = (Path(__file__).parents[1] / "README.md").read_text(encoding="utf-8")
    examples = [block.split("```")[0] for block in readme.split("```python\n")[1:]]
    assert len(examples) == 3
    for example in examples:
        if "DurableText" in rhapsode.__all__ or "DurableText" not in example:
            exec(example, {})


def test_typed_exports():
    root = Path(rhapsode.__file__).parent
    assert (root / "py.typed").is_file()
    tree = ast.parse((root / "_native.pyi").read_text())
    classes = {node.name: node for node in ast.walk(tree) if isinstance(node, ast.ClassDef)}
    if sys.platform == "win32":
        for name in ("DurableText", "Manifest", "ViewVersion", "Receipt"):
            del classes[name]
    functions = {node.name for node in tree.body if isinstance(node, ast.FunctionDef)}
    named = (node.target.id for node in tree.body if isinstance(node, ast.AnnAssign))
    aliases = {name for name in named if not name.startswith("_")}
    assert set(classes) | functions | aliases == set(rhapsode.__all__)
    for name, declaration in classes.items():
        cls = getattr(rhapsode, name)
        for method in declaration.body:
            if isinstance(method, ast.FunctionDef):
                assert hasattr(cls, method.name), (name, method.name)


def test_subinterpreter_cannot_claim_cached_types():
    module = next(
        (m for m in ("_interpreters", "_xxsubinterpreters") if util.find_spec(m)), None
    )
    if not module:
        pytest.skip("CPython subinterpreter support unavailable")
    code = textwrap.dedent(f"""
        import {module} as api
        import sys

        try:
            sub = api.create("legacy") if api.__name__ == "_interpreters" else api.create(isolated=False)
        except TypeError:
            sub = api.create()
        try:
            check = '''
        import sys
        sys.path.insert(0, root)
        try:
            import rhapsode
        except ImportError as e:
            assert 'main CPython interpreter' in str(e), str(e)
        else:
            raise AssertionError('subinterpreter initialized Rhapsode')
        '''
            failure = api.run_string(sub, check, shared={{"root": sys.argv[1]}})
            assert failure is None, failure
        finally:
            api.destroy(sub)
        import rhapsode
        assert rhapsode.Text(42, exclusive_station=1).text() == ""
    """)
    subprocess.run(
        [sys.executable, "-I", "-c", code, str(Path(rhapsode.__file__).parents[1])],
        check=True, timeout=30,
    )


def test_restarted_runtime_rejects_cached_types(tmp_path):
    compiler = shutil.which("cc")
    include = Path(sysconfig.get_path("include"))
    if os.name != "posix" or not compiler or not (include / "Python.h").is_file():
        pytest.skip("requires POSIX, cc and CPython headers")
    framework = sysconfig.get_config_var("PYTHONFRAMEWORK")
    if framework:
        library = Path(sys.base_prefix) / framework
        rpath = Path(sysconfig.get_config_var("PYTHONFRAMEWORKPREFIX"))
    else:
        rpath = Path(sysconfig.get_config_var("LIBDIR") or "")
        library = rpath / (sysconfig.get_config_var("LDLIBRARY") or "")
    if not library.is_file() or library.suffix == ".a":
        pytest.skip("requires a shared CPython library")
    launcher = tmp_path / "restart"
    source = Path(__file__).with_name("fixtures") / "restart_cpython.c"
    subprocess.run(
        [compiler, "-I", include, "-I", sysconfig.get_path("platinclude"), source,
         library, "-Xlinker", "-rpath", "-Xlinker", rpath, "-o", launcher],
        check=True, timeout=30,
    )
    prefix = f"import sys\nsys.path.insert(0, {str(Path(rhapsode.__file__).parents[1])!r})\n"
    first = prefix + "import rhapsode\nassert not rhapsode.Text(1, exclusive_station=0)"
    second = prefix + textwrap.dedent("""
        try:
            import rhapsode
        except ImportError as error:
            assert "after CPython finalization" in str(error), error
        else:
            raise AssertionError("reinitialized cached Rhapsode types")
    """)
    env = os.environ.copy()
    if sys.platform == "darwin" and not framework:
        env["DYLD_LIBRARY_PATH"] = str(rpath)
    subprocess.run([launcher, sys.base_prefix, first, second], env=env, check=True, timeout=30)
