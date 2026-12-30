"""The installed package: its wheel, its stubs, and its interpreter boundary."""

import ast
from email.parser import Parser
from importlib import import_module, metadata, util
import inspect
from pathlib import Path
import re
import subprocess
import sys
import textwrap

import pytest

import wolves
from wolves import _native

ROOT = Path(wolves.__file__).parent
REPOSITORY = Path(__file__).parents[2]
STUBS = ast.parse((ROOT / "_native.pyi").read_text(encoding="utf-8"))
CLASSES = {node.name: node for node in STUBS.body if isinstance(node, ast.ClassDef)}
FUNCTIONS = {node.name for node in STUBS.body if isinstance(node, ast.FunctionDef)}
MODULES = [wolves] + [
    import_module(f"wolves.{path.stem}")
    for path in ROOT.glob("*.py")
    if not path.stem.startswith("__")
]
# Two modules have these names. `_native` holds all classes, so it has those of `wolves.lineage` by another one.
ALIASES = {
    ("wolves.lineage", "Clearance"): "LineageClearance",
    ("wolves.lineage", "FlowViolation"): "LineageFlowViolation",
    ("wolves.lineage", "Trail"): "LineageTrail",
}


def inside(module, name):
    """What `_native` calls the `name` of `module`."""
    return ALIASES.get((module.__name__, name), name)


def test_installed_wheel():
    package = metadata.distribution("wolves")
    tags = Parser().parsestr(package.read_text("WHEEL")).get_all("Tag")
    assert tags and all(tag.startswith("cp310-abi3-") for tag in tags)
    folder = f"wolves-{package.version}.dist-info/licenses"
    files = {file.as_posix(): file for file in package.files}
    for name in ("LICENSE-APACHE", "LICENSE-MIT"):
        installed = files[f"{folder}/licenses/{name}"].read_text()
        # In the monorepo, the licenses lie at its own root.
        original = REPOSITORY / name
        assert not original.exists() or installed == original.read_text()
    assert package.metadata["License-Expression"] == "MIT OR Apache-2.0"
    assert package.requires is None
    assert (ROOT / "py.typed").is_file()
    notices = files[f"{folder}/THIRD-PARTY-NOTICES.txt"].read_text()
    assert notices == (REPOSITORY / "py/THIRD-PARTY-NOTICES.txt").read_text(encoding="utf-8")


def test_every_name_is_exported_by_one_module_and_stubbed():
    exported = [inside(module, name) for module in MODULES for name in module.__all__]
    assert sorted(exported) == sorted({*CLASSES, *FUNCTIONS})
    native = {name for name in vars(_native) if not name.startswith("_")}
    assert native == set(exported)
    for module in MODULES:
        assert list(module.__all__) == sorted(module.__all__)
        for name in module.__all__:
            thing = getattr(module, name)
            assert thing is getattr(_native, inside(module, name))
            if inside(module, name) in CLASSES:
                assert (thing.__module__, thing.__name__) == (module.__name__, name)
    # Only a name that is taken gets another one.
    for (module, name), alias in ALIASES.items():
        assert getattr(wolves, name) is getattr(_native, name) is not getattr(_native, alias)
        assert getattr(import_module(module), name) is getattr(_native, alias)


def members(cls, declared):
    """What a class adds to `object`, apart from what every class has."""
    common = {"__doc__", "__module__", "__weakref__", "__repr__", "__str__"}
    # `copy` leaves this behind on a class that it could not copy.
    common.add("__slotnames__")
    # CPython adds all six comparisons for a class that has one. Values refuse to be ordered.
    ordering = {"__lt__", "__le__", "__gt__", "__ge__"}
    # PyO3 gives this to every enum, by position. JSON and `value` go by name.
    implied = (ordering | {"__int__"}) - declared
    return {name for name in vars(cls) if name not in common | implied}


@pytest.mark.parametrize("name", CLASSES)
def test_stubs_declare_what_there_is(name):
    cls = getattr(_native, name)
    body = CLASSES[name].body
    methods = {node.name: node for node in body if isinstance(node, ast.FunctionDef)}
    fields = {node.target.id for node in body if isinstance(node, ast.AnnAssign)}
    if issubclass(cls, Exception):
        return
    assert "final" in {d.id for d in CLASSES[name].decorator_list}
    if "__new__" not in vars(cls):
        # A required argument that has no value tells a type checker what a call does.
        with pytest.raises(TypeError, match="No constructor|cannot create"):
            cls()
        parameters = methods.pop("__new__").args.posonlyargs
        assert [ast.unparse(arg.annotation) for arg in parameters[1:]] == ["NoReturn"]
    declared = methods.keys() | fields
    assert members(cls, declared) == declared
    for method, node in methods.items():
        if method.startswith("__"):
            continue
        attribute = vars(cls)[method]
        kinds = {d.id for d in node.decorator_list if isinstance(d, ast.Name)}
        assert ("property" in kinds) == (type(attribute).__name__ == "getset_descriptor"), method
        assert ("staticmethod" in kinds) == isinstance(attribute, staticmethod), method
        if "property" not in kinds:
            assert taken(attribute, "staticmethod" in kinds) == stubbed(node), method
    if "__new__" in methods:
        assert taken(cls, True) == stubbed(methods["__new__"])


def taken(call, whole):
    """Name, kind, and optionality of what a call takes, without the instance."""
    given = list(inspect.signature(call).parameters.values())
    return [(p.name, p.kind.name, p.default is not p.empty) for p in (given if whole else given[1:])]


def stubbed(node):
    """The same of a function in the stubs."""
    args = node.args
    places = args.posonlyargs + args.args
    optional = len(places) - len(args.defaults)
    by_place = [
        (arg.arg, "POSITIONAL_OR_KEYWORD", index >= optional)
        for index, arg in enumerate(places)
        if arg.arg not in ("self", "cls")
    ]
    pairs = zip(args.kwonlyargs, args.kw_defaults)
    return by_place + [(arg.arg, "KEYWORD_ONLY", default is not None) for arg, default in pairs]


def test_values_are_their_own_copies():
    identities = {
        "Affordance",
        "LeaseTable",
        "Means",
        "LineageTrail",
        "Parcel",
        "Raiser",
        "RelayClaim",
        "SourceRegistry",
        "Trail",
    }
    for name in CLASSES.keys() - identities:
        cls = getattr(_native, name)
        assert issubclass(cls, Exception) or {"__copy__", "__deepcopy__"} <= vars(cls).keys(), name


def test_functions_are_stubbed():
    for node in STUBS.body:
        if isinstance(node, ast.FunctionDef):
            assert taken(getattr(_native, node.name), True) == stubbed(node)


def test_an_unknown_keyword_is_refused_as_python_does(stranger):
    for name, node in CLASSES.items():
        cls = getattr(_native, name)
        if "__new__" in vars(cls) and not issubclass(cls, Exception):
            required = {name: stranger for name, _, optional in taken(cls, True) if not optional}
            with pytest.raises(TypeError, match="unexpected keyword|takes no"):
                cls(**required, unknown=1)


def test_a_wrong_type_is_refused_without_its_name(stranger, unnamed):
    calls = [getattr(_native, name) for name in FUNCTIONS]
    for name, node in CLASSES.items():
        cls = getattr(_native, name)
        if issubclass(cls, Exception):
            continue
        if "__new__" in vars(cls):
            calls.append(cls)
        calls += [getattr(cls, key) for key in vars(cls) if isinstance(vars(cls)[key], staticmethod)]
    tried = 0
    for call in calls:
        given = taken(call, True)
        if given:
            tried += 1
            unnamed(call, **{name: stranger for name, _, _ in given})
    assert tried


def test_a_second_interpreter_is_refused():
    module = next(
        (name for name in ("_interpreters", "_xxsubinterpreters") if util.find_spec(name)), None
    )
    if not module:
        pytest.skip("CPython subinterpreter support unavailable")
    code = textwrap.dedent(f"""
        import {module} as api
        import sys

        def refused():
            try:
                legacy = api.__name__ == "_interpreters"
                sub = api.create("legacy") if legacy else api.create(isolated=False)
            except TypeError:
                sub = api.create()
            failure = api.run_string(sub, check, shared={{"root": sys.argv[1]}})
            assert failure is None, failure
            api.destroy(sub)

        check = '''
        import sys
        sys.path.insert(0, root)
        try:
            import wolves
        except ImportError as error:
            assert 'main CPython interpreter' in str(error), str(error)
        else:
            raise AssertionError('a second interpreter initialized wolves')
        '''
        refused()
        sys.path.insert(0, sys.argv[1])
        import wolves
        assert wolves.PolicyGrant("a").principal == "a"
        refused()
        assert wolves.PolicyGrant("a").principal == "a"
    """)
    subprocess.run([sys.executable, "-I", "-c", code, str(ROOT.parent)], check=True, timeout=30)


def test_the_notices_cover_every_locked_crate():
    package = Path(__file__).parents[1]
    notices = (package / "THIRD-PARTY-NOTICES.txt").read_text(encoding="utf-8").splitlines()
    lock = (package / "Cargo.lock").read_text(encoding="utf-8")
    locked = re.findall(r'^name = "(.+)"\nversion = "(.+)"\nsource = ', lock, re.M)
    assert locked
    for name, version in locked:
        assert any(line.startswith(f"{name} {version}  ") for line in notices), name
        assert any(line.startswith(f"{name} {version} LICENSE") for line in notices), name


def test_the_readme_runs():
    readme = Path(__file__).parents[1] / "README.md"
    blocks = readme.read_text(encoding="utf-8").split("```python\n")[1:]
    assert blocks
    scope = {}
    for block in blocks:
        exec(block.split("```")[0], scope)
