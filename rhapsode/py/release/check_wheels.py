"""Usage: check_wheels.py TARGET ARCHIVE WHEEL [DIRECTORY]

Checks one built wheel against the target and the source archive it was built for. With a
directory, writes the wheel there without the paths of the machine that built it, which
maturin records in the SBOM.

It guards against mistakes in our own builds. A hostile build could still deceive it.
"""

import base64
import csv
import email
import hashlib
import io
import json
import os
import posixpath
import re
import struct
import subprocess
import sys
import tarfile
import tempfile
import zipfile
from pathlib import Path

Entries = list[tuple[zipfile.ZipInfo, bytes]]

# The platform tag, the name of the native module, and its object format and processor.
TARGETS = {
    "mac-arm64": ("macosx_11_0_arm64", "_native.abi3.so", ("Mach-O", 0x0100000C_00000000)),
    "mac-x64": ("macosx_10_12_x86_64", "_native.abi3.so", ("Mach-O", 0x01000007_00000003)),
    "linux-x64": ("manylinux_2_28_x86_64", "_native.abi3.so", ("ELF", 62)),
    "linux-arm64": ("manylinux_2_28_aarch64", "_native.abi3.so", ("ELF", 183)),
    "win-x64": ("win_amd64", "_native.pyd", ("PE", 0x8664)),
}
APPLE = {"/usr/lib/libSystem.B.dylib", "/usr/lib/libiconv.2.dylib"}
GNU = {"libc.so.6", "libdl.so.2", "libm.so.6", "libpthread.so.0"}
WINDOWS = {"KERNEL32.dll", "USERENV.dll", "WS2_32.dll", "bcryptprimitives.dll", "ntdll.dll", "python3.dll"} | {
    f"api-ms-win-{name}.dll"
    for name in ("core-synch-l1-2-0", "crt-heap-l1-1-0", "crt-runtime-l1-1-0", "crt-stdio-l1-1-0", "crt-string-l1-1-0")
}
# The libraries a native module may load. Each target has them, whatever its Python.
SYSTEM = {
    "mac-arm64": APPLE,
    "mac-x64": APPLE,
    "linux-x64": GNU | {"ld-linux-x86-64.so.2"},
    "linux-arm64": GNU | {"ld-linux-aarch64.so.1"},
    "win-x64": WINDOWS,
}
# Files a wheel takes unchanged from the source archive. In both, `{info}` holds metadata.
COPIED = {
    "rhapsode/__init__.py": "python/rhapsode/__init__.py",
    "rhapsode/_native.pyi": "python/rhapsode/_native.pyi",
    "rhapsode/py.typed": "python/rhapsode/py.typed",
    "{info}/METADATA": "PKG-INFO",
    "{info}/licenses/licenses/LICENSE-APACHE": "licenses/LICENSE-APACHE",
    "{info}/licenses/licenses/LICENSE-MIT": "licenses/LICENSE-MIT",
    "{info}/licenses/THIRD-PARTY-NOTICES.txt": "THIRD-PARTY-NOTICES.txt",
}
SBOM = "sboms/rhapsode-py.cyclonedx.json"
# The places of this build, between colons. No file may name one.
OWN = [os.fsencode(path) for path in os.environ.get("LOCAL_PATHS", "").split(":") if path]
# Any place like those. What the build makes may not name one, but a README may.
PLACES = re.compile(rb"/(?:Users|Volumes|private|tmp|var/folders)/[\w./+-]+|/home/(?!builder/)[\w./+-]+")


def digest(data: bytes) -> str:
    return "sha256=" + base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b"=").decode()


def read(wheel: Path) -> Entries:
    with zipfile.ZipFile(wheel) as archive:
        return [(info, archive.read(info)) for info in archive.infolist()]


class Source:
    """The source archive, named by its version, and what a wheel takes from it."""

    def __init__(self, archive: Path) -> None:
        root = archive.name.removesuffix(".tar.gz")
        self.version = root.removeprefix("rhapsode-")
        self.info = f"{root}.dist-info"
        self.problems: list[str] = []
        files = {}
        with tarfile.open(archive) as source:
            for member in source:
                file = source.extractfile(member) if member.isfile() else None
                # Unpacking must give one file for each name, inside the root.
                single = member.name == posixpath.normpath(member.name) and member.name not in files
                if not file or not member.name.startswith(f"{root}/") or not single:
                    self.problems.append(f"the source archive holds {member.name}")
                    continue
                files[member.name] = file.read()
                named = [place for place in OWN if place in os.fsencode(member.name) or place in files[member.name]]
                if named:
                    self.problems.append(f"{member.name} names {named}")
        self.copied = {path.format(info=self.info): files[f"{root}/{origin}"] for path, origin in COPIED.items()}


def plain(sbom: bytes) -> bytes:
    """The same JSON with nothing escaped needlessly, so that a path in it is found as text."""
    return json.dumps(json.loads(sbom), ensure_ascii=False).encode()


def scrub(source: Source, entries: Entries) -> Entries:
    """Names the unpacked source archive `/src/rhapsode-<version>`, whatever held it."""
    root = b"/rhapsode-" + source.version.encode()
    # Greedy, so that a parent directory with the same name goes too.
    held = re.compile(rb"file://([^\"#?]*)" + re.escape(root) + rb"(?=[\"#?/])")
    changed = {}
    for info, data in entries:
        if info.filename == f"{source.info}/{SBOM}":
            data = plain(data)
            if len(set(held.findall(data))) == 1:
                changed[info.filename] = held.sub(b"file:///src" + root, data)
    result = []
    for info, data in entries:
        if info.filename == f"{source.info}/RECORD":
            text = io.StringIO()
            csv.writer(text, lineterminator="\n").writerows(
                [name, digest(changed[name]), len(changed[name])] if name in changed else [name, *rest]
                for name, *rest in csv.reader(io.StringIO(data.decode()))
            )
            data = text.getvalue().encode()
        result.append((info, changed.get(info.filename, data)))
    return result


def file_problems(source: Source, module: str, entries: Entries) -> list[str]:
    """A wheel holds these files once each, and RECORD has the hash and size of all but itself."""
    record = f"{source.info}/RECORD"
    built = [f"rhapsode/{module}", f"{source.info}/WHEEL", f"{source.info}/{SBOM}", record]
    names = sorted(info.filename for info, _ in entries)
    if names != sorted([*source.copied, *built]):
        return [f"holds the files {names}"]
    files = {info.filename: data for info, data in entries}
    rows = sorted(csv.reader(io.StringIO(files[record].decode())))
    if rows != sorted(
        [name, "", ""] if name == record else [name, digest(data), str(len(data))] for name, data in files.items()
    ):
        return ["RECORD does not match the files"]
    try:
        plain(files[f"{source.info}/{SBOM}"])
    except ValueError:
        return ["the SBOM is not JSON"]
    return [f"{name} is not that of the source archive" for name in source.copied if files[name] != source.copied[name]]


def library(data: bytes) -> tuple[str, int]:
    """The object format and processor of a shared library."""
    if data[:4] == b"\xcf\xfa\xed\xfe":
        processor, variant, kind = struct.unpack_from("<III", data, 4)
        if kind in (6, 8):  # MH_DYLIB, MH_BUNDLE
            # The high byte of the variant holds capabilities, not a processor.
            return "Mach-O", processor << 32 | variant & 0x00FF_FFFF
    if data[:6] == b"\x7fELF\x02\x01":
        kind, processor = struct.unpack_from("<HH", data, 16)
        if kind == 3:  # ET_DYN
            return "ELF", processor
    if data[:2] == b"MZ":
        header = struct.unpack_from("<I", data, 0x3C)[0]
        if data[header : header + 4] == b"PE\0\0":
            processor, kind = struct.unpack_from("<H16xH", data, header + 4)
            if kind & 0x2000:  # IMAGE_FILE_DLL
                return "PE", processor
    return "no library", 0


def tool(name: str, *arguments: str) -> str:
    return subprocess.run(["xcrun", name, *arguments], stdout=subprocess.PIPE, text=True, check=True).stdout


def inspect(form: str, data: bytes) -> tuple[str, str]:
    """What LLVM prints of a native module: its symbols, or its sections in a PE file, and its headers."""
    with tempfile.TemporaryDirectory() as folder:
        module = Path(folder, "native")
        module.write_bytes(data)
        listing = {
            "PE": ["llvm-objdump", "-h"],
            "ELF": ["llvm-nm", "-D", "--defined-only"],
            "Mach-O": ["llvm-nm", "-gU"],
        }[form]
        return tool(*listing, str(module)), tool("llvm-objdump", "-p", str(module))


def entry_points(form: str, listing: str, headers: str) -> set[str]:
    """The exported functions that Python could take for an entry point."""
    if form != "PE":
        functions = re.findall(r"^[0-9a-f]+ T (\S+)$", listing, re.M)
        # Mach-O puts an underscore before every C symbol.
        functions = [name.removeprefix("_") if form == "Mach-O" else name for name in functions]
        return {name for name in functions if "PyInit" in name}
    base = re.search(r"^ImageBase\s+([0-9a-f]+)$", headers, re.M)
    if not base:
        return set()
    code = [
        range(int(start, 16), int(start, 16) + int(size, 16))
        for size, start in re.findall(r"^\s*\d+ \S+\s+([0-9a-f]{8}) ([0-9a-f]{16}) TEXT", listing, re.M)
    ]
    # The import tables come before the export table, in the same print.
    exports = headers.partition("\nExport Table:\n")[2]
    rows = re.findall(r"^\s+\d+\s+0x([0-9a-f]+)\s+(\S*PyInit\S*)$", exports, re.M)
    return {name for offset, name in rows if any(int(base[1], 16) + int(offset, 16) in part for part in code)}


def glibc_needs(headers: str) -> set[str]:
    references = headers.partition("\nVersion References:\n")[2]
    return set(re.findall(r"^ +0x\S+ 0x\S+ \d+ GLIBC_(\S+)$", references, re.M))


def macos_needs(headers: str) -> set[str]:
    old = r"^ +cmd LC_VERSION_MIN_MACOSX\n(?: .*\n)*? +version (\S+)$"
    new = r"^ +cmd LC_BUILD_VERSION\n(?: .*\n)*? +platform macos\n(?: .*\n)*? +minos (\S+)$"
    return {version for command in (old, new) for version in re.findall(command, headers, re.M)}


def loads(form: str, headers: str) -> set[str]:
    """The libraries that a native module needs."""
    row = {
        "PE": r"^ +DLL Name: (.+)$",
        "ELF": r"^ +NEEDED +(.+)$",
        # Every command that names a library, except the one that names the module itself.
        "Mach-O": r"^ +cmd LC_(?!ID_)\w*DYLIB\n(?: .*\n)*? +name (.+) \(offset \d+\)$",
    }[form]
    return set(re.findall(row, headers, re.M))


def searches(headers: str) -> set[str]:
    """The directories where a native module has its libraries sought. Ours needs none."""
    elf = r"^ +(?:RPATH|RUNPATH) +(.+)$"
    macho = r"^ +cmd LC_RPATH\n(?: .*\n)*? +path (.+) \(offset \d+\)$"
    return {path for row in (elf, macho) for path in re.findall(row, headers, re.M)}


def is_program(headers: str) -> bool:
    """Whether an ELF file that looks like a library is a program, which Python cannot load."""
    flags = re.search(r"^ +FLAGS_1 +0x([0-9a-f]+)$", headers, re.M)
    return flags is not None and int(flags[1], 16) & 0x0800_0000 != 0  # DF_1_PIE


def built_problems(target: str, source: Source, name: str, entries: Entries) -> list[str]:
    """Checks what the build made: the tags, the SBOM and the native module."""
    platform, module, expected = TARGETS[target]
    files = {info.filename: data for info, data in entries}
    sbom = files[f"{source.info}/{SBOM}"] = plain(files[f"{source.info}/{SBOM}"])
    found = []
    for path, data in files.items():
        local = {place for place in OWN if place in data}
        if path not in source.copied:
            local |= set(PLACES.findall(data))
        if local:
            found.append(f"{path} names {sorted(local)[:3]}")

    tag = f"cp310-abi3-{platform}"
    if name != f"rhapsode-{source.version}-{tag}.whl":
        found.append(f"{target} {source.version} must be tagged {tag}")
    if (tags := email.message_from_bytes(files[f"{source.info}/WHEEL"]).get_all("Tag")) != [tag]:
        found.append(f"WHEEL has the tags {tags}")

    inside = rf"file://(?:\.|/src/rhapsode-{re.escape(source.version)}(?:/py|/rhapsody)?)(?=[\"#?])".encode()
    if not len(re.findall(rb"file:", sbom)) == len(re.findall(inside, sbom)) > 0:
        found.append("the SBOM names files outside one source archive")

    data = files[f"rhapsode/{module}"]
    if (built := library(data)) != expected:
        return [*found, f"the native module is {built}, not {expected}"]
    listing, headers = inspect(built[0], data)
    if (names := entry_points(built[0], listing, headers)) != {"PyInit__native"}:
        found.append(f"the native module exports {sorted(names)}")
    loaded = loads(built[0], headers)
    if foreign := loaded - SYSTEM[target]:
        found.append(f"the native module loads {sorted(foreign)}")
    # Only this one serves every later version of Python. Elsewhere Python is already there.
    if not loaded or built[0] == "PE" and "python3.dll" not in loaded:
        found.append(f"the native module loads only {sorted(loaded)}")
    if sought := searches(headers):
        found.append(f"the native module searches {sorted(sought)}")
    if is_program(headers):
        found.append("the native module is a program")
    if baseline := re.match(r"(manylinux|macosx)_(\d+)_(\d+)_", platform):
        system, needs = {
            "manylinux": ("glibc", glibc_needs(headers)),
            "macosx": ("macOS", macos_needs(headers)),
        }[baseline[1]]
        # A need without a number, such as ABI_DT_RELR, came with a later glibc.
        limit = (int(baseline[2]), int(baseline[3]))
        late = {v for v in needs if not v[0].isdigit() or tuple(map(int, v.split("."))) > limit}
        if late or not needs:
            found.append(f"needs {system} {sorted(late)}")
    return found


def publish(final: Path, entries: Entries) -> bool:
    """Writes a wheel whole or not at all, and never over another."""
    handle, part = tempfile.mkstemp(dir=final.parent, prefix=".")
    try:
        with os.fdopen(handle, "wb") as file, zipfile.ZipFile(file, "w") as archive:
            for old, data in entries:
                # Without the comments and extra fields of the old entry.
                info = zipfile.ZipInfo(old.filename, old.date_time)
                info.external_attr = old.external_attr
                info.compress_type = zipfile.ZIP_DEFLATED
                archive.writestr(info, data)
        os.chmod(part, 0o644)
        os.link(part, final)
    except FileExistsError:
        return False
    finally:
        os.unlink(part)
    return True


def check(target: str, source: Source, wheel: Path, directory: Path | None = None) -> list[str]:
    """Returns what is wrong. If nothing is, writes the scrubbed wheel to the directory."""
    entries = read(wheel)
    # What maturin wrote must be whole before any of it is rewritten.
    if found := source.problems + file_problems(source, TARGETS[target][1], entries):
        return found
    if directory:
        entries = scrub(source, entries)
    found = file_problems(source, TARGETS[target][1], entries)
    found += built_problems(target, source, wheel.name, entries)
    if directory and not found and not publish(directory / wheel.name, entries):
        found.append(f"{directory / wheel.name} already exists")
    return found


def main(arguments: list[str]) -> int:
    if len(arguments) not in (3, 4) or arguments[0] not in TARGETS:
        print(__doc__, file=sys.stderr)
        return 2
    target, archive, wheel, *directory = arguments
    found = check(target, Source(Path(archive)), Path(wheel), *map(Path, directory))
    for problem in found:
        print(f"{Path(wheel).name}: {problem}", file=sys.stderr)
    if not found:
        print(f"{Path(wheel).name}: ok")
    return int(bool(found))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
