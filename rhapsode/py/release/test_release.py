import io
import os
import re
import select
import signal
import struct
import subprocess
import sys
import tarfile
import time
import warnings
import zipfile
from pathlib import Path

import check_wheels
import pytest

on_macos = pytest.mark.skipif(sys.platform != "darwin", reason="wheels.sh runs on macOS")
HELD = "/Volumes/disk/rhapsode-2026/rhapsode-0.2.0/build/.tmp1"


def macho(processor, kind=6):
    return b"\xcf\xfa\xed\xfe" + struct.pack("<III", processor >> 32, processor & 0xFFFF_FFFF, kind)


def elf(processor, kind=3):
    return b"\x7fELF\x02\x01".ljust(16, b"\0") + struct.pack("<HH", kind, processor)


def pe(processor, kind=0x2022):
    return b"MZ".ljust(0x3C, b"\0") + struct.pack("<I4sH16xH", 0x40, b"PE\0\0", processor, kind)


HEADERS = {
    "mac-arm64": macho(0x0100000C_00000000),
    "mac-x64": macho(0x01000007_00000003),
    "linux-x64": elf(62),
    "linux-arm64": elf(183),
    "win-x64": pe(0x8664),
}
INFO = "rhapsode-0.2.0.dist-info"
SBOM = f"{INFO}/{check_wheels.SBOM}"
README = Path(__file__).parents[1].joinpath("README.md").read_bytes()
COPIED = {
    path.format(info=INFO): b"Metadata-Version: 2.4\n\n" + README if path.endswith("METADATA") else path.encode()
    for path in check_wheels.COPIED
}


# What LLVM 21 prints for the wheels of 0.2.0, shortened.
LISTINGS = {
    "Mach-O": "000000000001a2b0 T _PyInit__native\n",
    "ELF": "00000000000a1b2c T PyInit__native\n",
    "PE": """
Sections:
Idx Name          Size     VMA              Type
  0 .text         00285ee6 0000000180001000 TEXT
  1 .rdata        000b1700 0000000180287000 DATA
""",
}
HEADERS_OF = {
    "Mach-O": """
Load command 8
       cmd LC_BUILD_VERSION
   cmdsize 32
  platform macos
       sdk 27.2
     minos 10.12
    ntools 1
Load command 12
          cmd LC_LOAD_DYLIB
      cmdsize 56
         name /usr/lib/libSystem.B.dylib (offset 24)
Load command 13
          cmd LC_ID_DYLIB
      cmdsize 64
         name @rpath/rhapsode._native.abi3.so (offset 24)
""",
    "ELF": """
Dynamic Section:
  NEEDED       libc.so.6
  NEEDED       libpthread.so.0
  SONAME       rhapsode._native.abi3.so
  FLAGS_1      0x0000000000000001

Version References:
  required from libpthread.so.0:
    0x09691a75 0x00 05 GLIBC_2.2.5
  required from libc.so.6:
    0x09691974 0x00 11 GLIBC_2.3.4
    0x06969188 0x00 08 GLIBC_2.28
""",
    "PE": """
ImageBase               0000000180000000

The Import Tables:
    DLL Name: python3.dll
    Hint/Ord  Name
        0  PyBytes_AsString

    DLL Name: KERNEL32.dll
    Hint/Ord  Name
        0  CloseHandle

Export Table:
 DLL name: rhapsode_py.dll
 Ordinal base: 1
 Ordinal      RVA  Name
       1  0x2b660  PyInit__native
       2  0x4e7f0  _CRT_INIT
""",
}


@pytest.fixture(autouse=True)
def printed(monkeypatch):
    """LLVM reads only whole libraries, so its output is given."""
    listings, headers = dict(LISTINGS), dict(HEADERS_OF)
    monkeypatch.setattr(check_wheels, "inspect", lambda form, data: (listings[form], headers[form]))
    return listings, headers


def contents(target):
    platform, module, _ = check_wheels.TARGETS[target]
    source = f"path+file://{HELD}/rhapsode-0.2.0"
    return COPIED | {
        f"rhapsode/{module}": HEADERS[target],
        f"{INFO}/WHEEL": f"Wheel-Version: 1.0\nTag: cp310-abi3-{platform}\n".encode(),
        SBOM: f'["{source}#a", "{source}/py#b", "{source}/rhapsody", "file://.#c"]'.encode(),
    }


def build(folder, target, files, record=lambda rows: rows, name=None):
    rows = [[path, check_wheels.digest(data), str(len(data))] for path, data in files.items()]
    rows = record([*rows, [f"{INFO}/RECORD", "", ""]])
    wheel = folder / (name or f"rhapsode-0.2.0-cp310-abi3-{check_wheels.TARGETS[target][0]}.whl")
    with zipfile.ZipFile(wheel, "w") as archive:
        for path, data in files.items():
            archive.writestr(path, data)
        archive.writestr(f"{INFO}/RECORD", "".join(",".join(row) + "\n" for row in rows))
    return wheel


def check(target, wheel, *directory, others=()):
    """The problems found, checked against a source archive with the copied files and others."""
    archive = wheel.with_name("rhapsode-0.2.0.tar.gz")
    copied = zip(check_wheels.COPIED.values(), COPIED.values(), strict=True)
    with tarfile.open(archive, "w:gz") as source:
        for name, data in [*((f"rhapsode-0.2.0/{origin}", data) for origin, data in copied), *others]:
            entry = tarfile.TarInfo(name)
            entry.size = len(data)
            source.addfile(entry, io.BytesIO(data))
    return check_wheels.check(target, check_wheels.Source(archive), wheel, *directory)


def refuse(reason, target, wheel, **others):
    """The wheel must be refused for this reason alone, and nothing written."""
    out = wheel.parent / "out"
    out.mkdir(exist_ok=True)
    found = check(target, wheel, out, **others)
    assert len(found) == 1 and reason in found[0], found
    assert not list(out.iterdir())


@pytest.mark.parametrize("target", check_wheels.TARGETS)
def test_a_whole_wheel_passes_and_loses_its_local_paths(tmp_path, target):
    wheel = build(tmp_path, target, contents(target))
    names = [found.split(" names ")[0] for found in check(target, wheel)]
    assert names == [SBOM, "the SBOM"]
    out = tmp_path / "out"
    out.mkdir()
    assert check(target, wheel, out) == []
    written = {info.filename: (info, data) for info, data in check_wheels.read(out / wheel.name)}
    source = "file:///src/rhapsode-0.2.0"
    assert written[SBOM][1].decode() == (
        f'["path+{source}#a", "path+{source}/py#b", "path+{source}/rhapsody", "file://.#c"]'
    )
    assert not any(info.comment or info.extra for info, _ in written.values())
    assert check(target, out / wheel.name) == []
    # A finished wheel is never replaced, and nothing else is left behind.
    whole = (out / wheel.name).read_bytes()
    assert check(target, wheel, out) == [f"{out / wheel.name} already exists"]
    assert (out / wheel.name).read_bytes() == whole
    assert {path.name for path in out.iterdir()} == {"rhapsode-0.2.0.tar.gz", wheel.name}


def test_the_command_reports_by_its_status(tmp_path, capsys):
    wheel = build(tmp_path, "mac-x64", contents("mac-x64"))
    check("mac-x64", wheel)
    (tmp_path / "out").mkdir()
    arguments = ["mac-x64", str(wheel.with_name("rhapsode-0.2.0.tar.gz")), str(wheel), str(tmp_path / "out")]
    assert [check_wheels.main(arguments), capsys.readouterr().out] == [0, f"{wheel.name}: ok\n"]
    assert check_wheels.main(arguments) == 1
    assert "already exists" in capsys.readouterr().err
    assert check_wheels.main(["mac", *arguments[1:]]) == 2


@pytest.mark.parametrize("path", ["rhapsode/_native.abi3.so", SBOM])
@pytest.mark.parametrize("column, value", [(1, ""), (1, "sha256=AAAA"), (2, ""), (2, "1")])
def test_a_wrong_record_is_refused_before_it_is_rewritten(tmp_path, path, column, value):
    def spoil(rows):
        next(row for row in rows if row[0] == path)[column] = value
        return rows

    refuse("RECORD does not match", "linux-x64", build(tmp_path, "linux-x64", contents("linux-x64"), spoil))


@pytest.mark.parametrize(
    "record", [lambda rows: rows[1:], lambda rows: [*rows, rows[0]], lambda rows: [*rows, ["x", "", ""]]]
)
def test_record_lists_every_file_once(tmp_path, record):
    refuse("RECORD does not match", "mac-x64", build(tmp_path, "mac-x64", contents("mac-x64"), record))


def test_a_wheel_holds_the_expected_files_and_no_others(tmp_path):
    whole = contents("win-x64")
    for path in whole:
        files = {name: data for name, data in whole.items() if name != path}
        moved = files | {path.replace(INFO, "elsewhere.dist-info").replace("rhapsode/", "other/"): whole[path]}
        for wrong in (files, moved, whole | moved):
            refuse("holds the files", "win-x64", build(tmp_path, "win-x64", wrong))
    wheel = build(tmp_path, "win-x64", whole)
    with warnings.catch_warnings(), zipfile.ZipFile(wheel, "a") as archive:
        warnings.simplefilter("ignore")
        archive.writestr("rhapsode/__init__.py", b"")
    refuse("holds the files", "win-x64", wheel)


@pytest.mark.parametrize(
    "target, name",
    [
        ("win-x64", "_native.abi3.so"),
        ("linux-x64", "_native.pyd"),
        ("mac-arm64", "_native.cpython-312-darwin.so"),
    ],
)
def test_python_must_find_the_native_module(tmp_path, target, name):
    files = contents(target)
    data = files.pop(f"rhapsode/{check_wheels.TARGETS[target][1]}")
    refuse("holds the files", target, build(tmp_path, target, files | {f"rhapsode/{name}": data}))


@pytest.mark.parametrize("path", COPIED)
def test_copied_files_are_those_of_the_source_archive(tmp_path, path):
    files = contents("mac-x64") | {path: b"# Another README"}
    refuse(f"{path} is not that of", "mac-x64", build(tmp_path, "mac-x64", files))


@pytest.mark.parametrize("asked", check_wheels.TARGETS)
@pytest.mark.parametrize("built", check_wheels.TARGETS)
def test_a_native_module_for_another_target_is_refused(tmp_path, asked, built):
    files = contents(asked)
    files[f"rhapsode/{check_wheels.TARGETS[asked][1]}"] = HEADERS[built]
    if asked != built:
        refuse("the native module is", asked, build(tmp_path, asked, files))


@pytest.mark.parametrize(
    "target, data",
    [
        ("mac-arm64", macho(0x0100000C_00000000, kind=1)),
        ("mac-x64", macho(0x01000007_00000003, kind=2)),
        ("linux-x64", elf(62, kind=1)),
        ("linux-arm64", elf(183, kind=2)),
        ("win-x64", pe(0x8664, kind=0x22)),
    ],
)
def test_objects_and_programs_are_no_native_modules(tmp_path, target, data):
    files = contents(target) | {f"rhapsode/{check_wheels.TARGETS[target][1]}": data}
    refuse("the native module is ('no library'", target, build(tmp_path, target, files))


@pytest.mark.parametrize("target, variant", [("mac-x64", 0x01000007_00000008), ("mac-arm64", 0x0100000C_80000002)])
def test_a_module_for_newer_processors_only_is_refused(tmp_path, target, variant):
    # x86_64h and arm64e
    files = contents(target) | {f"rhapsode/{check_wheels.TARGETS[target][1]}": macho(variant)}
    refuse("the native module is ('Mach-O'", target, build(tmp_path, target, files))


def test_capabilities_are_no_other_processor():
    assert check_wheels.library(macho(0x01000007_80000003)) == check_wheels.TARGETS["mac-x64"][2]


@pytest.mark.parametrize(
    "target, form, usual, instead",
    [
        ("win-x64", "PE", "KERNEL32.dll", "python312.dll"),
        ("win-x64", "PE", "KERNEL32.dll", "libwinpthread-1.dll"),
        ("linux-x64", "ELF", "libpthread.so.0", "libpython3.12.so.1.0"),
        ("linux-x64", "ELF", "libpthread.so.0", "ld-linux-aarch64.so.1"),
        ("linux-arm64", "ELF", "libpthread.so.0", "ld-linux-x86-64.so.2"),
        ("linux-x64", "ELF", "libpthread.so.0", "libdl.so.1"),
        ("mac-x64", "Mach-O", "/usr/lib/libSystem.B.dylib", "@rpath/Python.framework/Versions/3.12/Python"),
        ("mac-x64", "Mach-O", "/usr/lib/libSystem.B.dylib", "/opt/homebrew/lib/libiconv.2.dylib"),
    ],
)
def test_a_library_that_the_target_may_lack_is_refused(tmp_path, printed, target, form, usual, instead):
    printed[1][form] = printed[1][form].replace(usual, instead)
    refuse(f"loads ['{instead}']", target, build(tmp_path, target, contents(target)))


@pytest.mark.parametrize(
    "target, form, before, row",
    [
        ("linux-x64", "ELF", "  SONAME ", "  RPATH        /opt/my lib\n"),
        ("linux-arm64", "ELF", "  SONAME ", "  RUNPATH      /opt/my lib\n"),
        ("mac-x64", "Mach-O", "Load command 13", "Load command 14\n          cmd LC_RPATH\n"
         "      cmdsize 32\n         path /opt/my lib (offset 12)\n"),
    ],
)
def test_a_module_searches_no_directory(tmp_path, printed, target, form, before, row):
    printed[1][form] = printed[1][form].replace(before, row + before)
    refuse("searches ['/opt/my lib']", target, build(tmp_path, target, contents(target)))


def test_a_program_that_looks_like_a_library_is_refused(tmp_path, printed):
    printed[1]["ELF"] = printed[1]["ELF"].replace("0x0000000000000001", "0x0000000008000001")
    refuse("the native module is a program", "linux-x64", build(tmp_path, "linux-x64", contents("linux-x64")))


@pytest.mark.parametrize("command", ["LC_LOAD_WEAK_DYLIB", "LC_REEXPORT_DYLIB"])
def test_a_library_is_refused_however_it_is_loaded(tmp_path, printed, command):
    row = f"Load command 14\n          cmd {command}\n      cmdsize 56\n         name /my lib/x.dylib (offset 24)\n"
    printed[1]["Mach-O"] += row
    refuse("loads ['/my lib/x.dylib']", "mac-x64", build(tmp_path, "mac-x64", contents("mac-x64")))


@pytest.mark.parametrize(
    "target, form, row, left",
    [
        ("win-x64", "PE", "    DLL Name: python3.dll\n", "['KERNEL32.dll']"),
        ("linux-x64", "ELF", "  NEEDED ", "[]"),
        ("mac-x64", "Mach-O", "          cmd LC_LOAD_DYLIB\n", "[]"),
    ],
)
def test_a_module_must_load_what_it_cannot_do_without(tmp_path, printed, target, form, row, left):
    printed[1][form] = printed[1][form].replace(row, "")
    refuse(f"loads only {left}", target, build(tmp_path, target, contents(target)))


def test_tags_must_be_those_of_the_target(tmp_path):
    files = contents("linux-x64")
    newer = "rhapsode-0.2.0-cp310-abi3-manylinux_2_34_x86_64.whl"
    refuse("must be tagged", "linux-x64", build(tmp_path, "linux-x64", files, name=newer))
    tag = b"Tag: cp310-abi3-manylinux_2_28_x86_64\n"
    for wrong in (b"Tag: cp312-cp312-manylinux_2_28_x86_64\n", tag + b"tag: py3-none-any\n", b"A: b\n\n" + tag):
        files[f"{INFO}/WHEEL"] = wrong
        refuse("WHEEL has the tags", "linux-x64", build(tmp_path, "linux-x64", files))


@pytest.mark.parametrize("need", ["2.29", "3.0", "2.28.1", "ABI_DT_RELR", "PRIVATE"])
def test_a_newer_glibc_than_the_tag_is_refused(tmp_path, printed, need):
    printed[1]["ELF"] += f"    0x06969188 0x00 08 GLIBC_{need}\n"
    refuse(f"needs glibc ['{need}']", "linux-x64", build(tmp_path, "linux-x64", contents("linux-x64")))


@pytest.mark.parametrize("target, version", [("mac-x64", "10.13"), ("mac-arm64", "11.1"), ("mac-arm64", "13.0")])
@pytest.mark.parametrize("command, key", [("LC_BUILD_VERSION", "minos"), ("LC_VERSION_MIN_MACOSX", "version")])
def test_a_newer_macos_than_the_tag_is_refused(tmp_path, printed, target, version, command, key):
    wheel = build(tmp_path, target, contents(target))
    usual = printed[1]["Mach-O"]

    def needing(least, command=command, platform="macos"):
        for old, new in [("LC_BUILD_VERSION", command), ("minos 10.12", f"{key} {least}"), ("macos", platform)]:
            assert old in usual
            printed[1]["Mach-O"] = printed[1]["Mach-O"].replace(old, new)
        found = check(target, wheel)
        printed[1]["Mach-O"] = usual
        return [problem for problem in found if "native module" in problem or "macOS" in problem]

    assert not needing({"mac-x64": "10.12", "mac-arm64": "11.0"}[target])
    assert needing(version) == [f"needs macOS ['{version}']"]
    assert needing(version, command="LC_SOURCE_VERSION") == ["needs macOS []"]
    if command == "LC_BUILD_VERSION":
        assert needing("10.12", platform="ios") == ["needs macOS []"]


@pytest.mark.parametrize(
    "target, form, found, instead",
    [
        ("mac-x64", "Mach-O", " T _PyInit__native", " T _PyInit_rhapsode._native"),
        ("linux-x64", "ELF", " T PyInit__native", " T PyInit_rhapsode._native"),
        ("win-x64", "PE", "0x2b660  PyInit__native", "0x2b660  PyInit_rhapsode._native"),
        # Neither data nor an import by that name is an entry point.
        ("mac-x64", "Mach-O", " T _PyInit__native", " D _PyInit__native"),
        ("linux-x64", "ELF", " T PyInit__native", " D PyInit__native"),
        ("win-x64", "PE", "0x2b660  PyInit__native", "0x287010  PyInit__native"),
        ("win-x64", "PE", "\nExport Table:", "        1  0x2b660  PyInit__native\n\nOther Table:"),
    ],
)
def test_python_must_find_the_entry_point(tmp_path, printed, target, form, found, instead):
    for prints in printed:
        prints[form] = prints[form].replace(found, instead)
    refuse("the native module exports", target, build(tmp_path, target, contents(target)))


@pytest.mark.parametrize(
    "url",
    [
        "file:///srv/build/x",
        "file:///src/rhapsode-0.2.0/../x",
        "file:///src/rhapsode-2026/x",
        "file:///one/rhapsode-0.2.0/py\", \"file:///two/rhapsode-0.2.0/rhapsody",
        "file:\\/\\/\\/srv\\/build\\/x",
        "none",
    ],
)
def test_the_sbom_names_only_the_source_archive(tmp_path, url):
    files = contents("win-x64") | {SBOM: f'["{url}"]'.encode()}
    refuse("the SBOM names files outside", "win-x64", build(tmp_path, "win-x64", files))


@pytest.mark.parametrize("sbom", [b"", b'["file://.#c"', b"\xff"])
def test_the_sbom_is_whole_json(tmp_path, sbom):
    refuse("the SBOM is not JSON", "win-x64", build(tmp_path, "win-x64", contents("win-x64") | {SBOM: sbom}))


@pytest.mark.parametrize(
    "path, found, instead",
    [
        ("rhapsode/_native.abi3.so", b"", b"/Users/someone/x"),
        (SBOM, b"]", b', "/Users/someone/x"]'),
        (SBOM, b"]", b', "\\/Users\\/someone\\u002fx"]'),
    ],
)
def test_places_like_those_of_a_build_are_refused(tmp_path, path, found, instead):
    files = contents("mac-arm64")
    files[path] = files[path].removesuffix(found) + instead
    refuse(f"{path} names", "mac-arm64", build(tmp_path, "mac-arm64", files))


def test_no_file_names_a_place_of_this_build(tmp_path, monkeypatch):
    wheel = build(tmp_path, "mac-arm64", contents("mac-arm64"))
    monkeypatch.setattr(check_wheels, "OWN", [b"/opt/jobs/7"])
    inside = "rhapsode-0.2.0/src/lib.rs"
    refuse(f"{inside} names", "mac-arm64", wheel, others=[(inside, b"// /opt/jobs/7/x")])
    named = "rhapsode-0.2.0/opt/jobs/7/lib.rs"
    refuse(f"{named} names", "mac-arm64", wheel, others=[(named, b"")])
    twice = "rhapsode-0.2.0/PKG-INFO"
    for name in ("elsewhere/lib.rs", "rhapsode-0.2.0/../lib.rs", "rhapsode-0.2.0/./PKG-INFO", twice):
        refuse(f"holds {name}", "mac-arm64", wheel, others=[(name, b"")])
    # An example of a path in the sources is no place of this build.
    assert check("mac-arm64", wheel, tmp_path / "out", others=[(inside, b"// /tmp/x")]) == []


def test_the_build_says_which_places_are_its_own():
    script = "import check_wheels; print(check_wheels.OWN)"
    here, environment = Path(__file__).parent, {"LOCAL_PATHS": "/opt/jobs::/srv/a b"}
    asked = subprocess.check_output([sys.executable, "-B", "-c", script], cwd=here, env=environment, text=True)
    assert asked == "[b'/opt/jobs', b'/srv/a b']\n"


def rehearsal(base, edit=lambda script: script, **other):
    """Commits wheels.sh beside programs that stand in for the builds and for the checker."""
    names = {"HOME": "home", "CARGO_HOME": "cargo", "RUSTUP_HOME": "rustup", "UV_CACHE_DIR": "uv", "ZIG_ENV": "zig"}
    places = {name: str(base / folder) for name, folder in names.items()}
    base.joinpath("zig/bin").mkdir(parents=True)
    base.joinpath("zig/ziglang").mkdir()
    programs = {
        "bin/python": 'echo "$ZIG_ENV/ziglang"',
        # Not the one that builds.
        "bin/zig": "echo 0.0.0",
        "ziglang/zig": "echo 0.14.1",
        "bin/cargo-zigbuild": "echo cargo-zigbuild 0.24.1",
        "bin/rustup": '[ "$1 $2" = "which --toolchain" ] && echo "$ZIG_ENV/$3/$4"',
        # The checker passes the wheel on and prints the places it was told.
        "bin/uv": """
            for arg; do
              [ "$arg" != --sdist ] || made=rhapsode-0.2.0.tar.gz
              [ "${last-}" != --out-dir ] || { mkdir -p "$arg" && : > "$arg/${made:=${arg##*/}.whl}"; }
              wheel=${last-} last=$arg
            done
            [ -z "${made-}" ] || { echo "$CARGO_TARGET_DIR $RUSTC $CARGO"; exit 0; }
            echo "$LOCAL_PATHS"
            if [ -e "$ZIG_ENV/refuse" ]; then case " $* " in *" linux-x64 "*) exit 1 ;; esac; fi
            cp "$wheel" "$last"
        """,
    }
    for name, does in (programs | other).items():
        program = base / "zig" / name
        program.write_text(f"#!/bin/sh\n{does}\n")
        program.chmod(0o755)
    # Another compiler that the caller prefers must not build a release.
    environment = places | {"PATH": "/usr/bin:/bin", "RUSTC": "/elsewhere/rustc", "CARGO": "/elsewhere/cargo"}
    release = base / "repository/py/release"
    release.mkdir(parents=True)
    script = release / "wheels.sh"
    script.write_text(edit(Path(__file__).with_name("wheels.sh").read_text()))
    author = ["-c", "user.name=t", "-c", "user.email=t@example.com"]
    for command in (["init", "-q"], ["add", "."], [*author, "commit", "-qm", "t"]):
        subprocess.run(["git", *command], cwd=base / "repository", env=environment, check=True)
    return places, ["sh", script, "HEAD", base / "new", "linux-x64"], environment


@on_macos
@pytest.mark.parametrize("passes", [True, False])
def test_a_build_ends_whole_and_tells_the_checker_its_places(tmp_path, passes):
    base = tmp_path.resolve()
    if not passes:
        base.joinpath("zig").mkdir()
        base.joinpath("zig/refuse").touch()
    places, command, environment = rehearsal(base)
    # All targets, so that one refusal has to keep the other wheels back.
    run = subprocess.run(command[:-1], env=environment, capture_output=True, text=True)
    assert (run.returncode == 0) == passes, run.stderr
    assert run.stdout.count(" built\n") == 4 + passes
    told = base.joinpath("new/logs/linux-x64.check").read_text().strip().split(":")
    assert told == [*places.values(), *(str(base / rest) for rest in ("zig/ziglang", "new"))]
    # The pinned compiler built it, in a directory that no other build shares.
    built = base.joinpath("new/logs/linux-x64.log").read_text().split()
    assert built == [str(base / rest) for rest in ("new/target/linux-x64", "zig/1.98.0/rustc", "zig/1.98.0/cargo")]
    dist = base / "new/dist"
    assert dist.exists() == passes
    wheels = {f"{target}.whl" for target in ("linux-arm64", "linux-x64", "mac-arm64", "mac-x64", "win-x64")}
    assert not passes or {path.name for path in dist.iterdir()} == {"rhapsode-0.2.0.tar.gz", *wheels}


@on_macos
@pytest.mark.parametrize(
    "tool, does, reason",
    [
        ("ziglang/zig", "echo 0.15.2", "/ziglang/zig is 0.15.2, not 0.14.1\n"),
        ("ziglang/zig", "exit 1", "/ziglang/zig is missing, not 0.14.1\n"),
        ("bin/cargo-zigbuild", "echo cargo-zigbuild 0.22.0", "is cargo-zigbuild 0.22.0, not cargo-zigbuild 0.24.1\n"),
    ],
)
def test_only_the_pinned_tools_build(tmp_path, tool, does, reason):
    _, command, environment = rehearsal(tmp_path.resolve(), **{tool: does})
    run = subprocess.run(command, env=environment, capture_output=True, text=True)
    assert run.returncode == 1 and run.stderr.endswith(reason), run.stderr
    assert not (tmp_path / "new").exists()


@on_macos
@pytest.mark.parametrize("name", ["SIGHUP", "SIGINT", "SIGTERM"])
@pytest.mark.parametrize("stage", ["launch", "sdist", "wheel"])
def test_stopping_a_build_stops_all_it_started(tmp_path, name, stage):
    base = tmp_path.resolve()
    sent = signal.Signals[name]
    # At this stage, the build starts a process of its own that takes no hint.
    uv = f"""
        case "$*" in
          *--{stage.replace("launch", "sdist")}*) sh -c 'trap "" TERM; : > "$ZIG_ENV/started"; exec sleep 61' ;;
          *--sdist*) mkdir -p "$TMPDIR/../sdist" && : > "$TMPDIR/../sdist/rhapsode-0.2.0.tar.gz" ;;
        esac
    """

    def stopping_itself(script):
        # Once its first job runs, but before the next command notes it.
        before, after = script.split('"$@" & running=')
        started = 'until [ -e "$ZIG_ENV/started" ]; do sleep 0.05; done'
        return f'{before}"$@" & {started}; kill -s {name[3:]} $$; running={after}'

    edit = {"edit": stopping_itself} if stage == "launch" else {}
    _, command, environment = rehearsal(base, **edit, **{"bin/uv": uv})
    # Every process of the build inherits one end, so the other ends when none is left.
    alive, inherited = os.pipe()
    # A shell cannot trap what it was started to ignore, as a background job is with SIGINT.
    run = subprocess.Popen(
        command, env=environment, pass_fds=[inherited], preexec_fn=lambda: signal.signal(sent, signal.SIG_DFL)
    )
    os.close(inherited)
    try:
        deadline = time.monotonic() + 30
        while stage != "launch" and not (base / "zig/started").exists():
            assert run.poll() is None and time.monotonic() < deadline
            time.sleep(0.05)
        if stage != "launch":
            run.send_signal(sent)
        assert run.wait(timeout=30) == 1
        assert select.select([alive], [], [], 30)[0] and os.read(alive, 1) == b""
    finally:
        os.close(alive)
        run.kill()
        run.wait()
    assert not (base / "new/dist").exists()


def test_the_pinned_tools_are_those_documented():
    here = Path(__file__).parent
    zig, zigbuild = re.findall(r'^pinned "(?:cargo-zigbuild )?([\d.]+)"', here.joinpath("wheels.sh").read_text(), re.M)
    assert f"ziglang=={zig} cargo-zigbuild=={zigbuild}\n" in here.joinpath("README.md").read_text()
    notices = here.parent.joinpath("THIRD-PARTY-NOTICES.txt").read_text()
    assert f"MinGW-w64 runtime from Zig {zig}, in the Windows wheel\n" in notices


@on_macos
def test_only_the_script_of_the_commit_builds_it(tmp_path):
    _, command, environment = rehearsal(tmp_path.resolve())
    script = command[1]
    script.write_text(script.read_text().replace("0.14.1", "0.15.2"))
    run = subprocess.run(command, env=environment, capture_output=True, text=True)
    assert (run.returncode, run.stderr) == (1, "this is not the wheels.sh of HEAD\n")
    assert not (tmp_path / "new").exists()


@on_macos
@pytest.mark.parametrize(
    "targets, said",
    [(["linux-amd64"], ("", "unknown target linux-amd64\n")), (["mac-x64", "win-x64"], ("Usage:", ""))],
)
def test_other_targets_build_nothing(tmp_path, targets, said):
    script = Path(__file__).with_name("wheels.sh")
    run = subprocess.run(["sh", script, "HEAD", tmp_path / "new", *targets], capture_output=True, text=True)
    assert (run.returncode, run.stdout[:6], run.stderr) == (2, *said)
    assert not (tmp_path / "new").exists()
