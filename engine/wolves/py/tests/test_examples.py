"""The examples run, and each of them asserts what it shows."""

from pathlib import Path
import runpy
import subprocess
import sys

import pytest

EXAMPLES = sorted((Path(__file__).parents[1] / "examples").glob("*.py"))


@pytest.mark.parametrize("path", EXAMPLES, ids=lambda path: path.stem)
def test_an_example_runs(path, capsys):
    runpy.run_path(str(path), run_name="__main__")
    assert capsys.readouterr().out


@pytest.mark.parametrize("path", EXAMPLES, ids=lambda path: path.stem)
def test_an_example_does_the_same_without_its_assertions(path):
    plain, optimized = (
        subprocess.run([sys.executable, *flags, path], capture_output=True, check=True).stdout
        for flags in ([], ["-O"])
    )
    assert plain and plain == optimized


def test_there_are_examples():
    assert EXAMPLES
