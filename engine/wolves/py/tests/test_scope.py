"""Scopes stand for subtrees, and no two holders share one."""

import copy
import itertools
import json
import pickle

import pytest

from wolves import InvalidInput, WolvesError
from wolves.scope import LeaseConflict, LeaseTable, ScopeSet, WriteLease


def test_a_set_is_reduced_and_sorted():
    scopes = ScopeSet(["src/a", "docs", "src", "src/b/c"])
    assert scopes.scopes == ("docs", "src")
    assert scopes == ScopeSet(["src", "docs"]) and hash(scopes) == hash(ScopeSet(["src", "docs"]))
    assert json.loads(scopes.to_json()) == ["docs", "src"]
    assert ScopeSet(["src", "/"]).scopes == ("/",)
    assert ScopeSet().scopes == ()


def test_covering_is_by_segment_and_overlapping_ignores_case():
    scopes = ScopeSet(["src"])
    assert scopes.covers("src") and scopes.covers("src/a.rs")
    assert not scopes.covers("srcs") and not scopes.covers("Src/a.rs")
    assert scopes.overlaps(ScopeSet(["Src/a.rs"])) and scopes.overlaps(ScopeSet(["/"]))
    assert not scopes.overlaps(ScopeSet(["docs"])) and not scopes.overlaps(ScopeSet())
    both = ScopeSet(["src", "docs/api"]).attenuate(ScopeSet(["src/a", "docs"]))
    assert both.scopes == ("docs/api", "src/a")


def test_a_table_gives_a_path_to_one_holder():
    table = LeaseTable()
    first = WriteLease("agent:a", ScopeSet(["src/engine"]))
    assert table.grant(first) is None
    assert table.grant(WriteLease("agent:b", ScopeSet(["docs"]))) is None
    with pytest.raises(LeaseConflict) as refused:
        table.grant(WriteLease("agent:b", ScopeSet(["docs", "src"])))
    error = refused.value
    assert isinstance(error, WolvesError) and error.code == "lease_conflict"
    assert (error.holder, error.held, error.requested) == ("agent:a", "src/engine", "src")
    # Only the attributes name them.
    assert not any(name in str(error) + repr(error) for name in ("agent:a", "agent:b", "src"))
    # The refusal changed nothing.
    assert [lease.holder for lease in table.leases] == ["agent:a", "agent:b"]
    assert table.permits("agent:b", "docs/x") and not table.permits("agent:b", "src/x")
    assert table.permits("agent:a", "src/engine/x") and not table.permits("agent:c", "docs/x")

    narrower = first.attenuate(WriteLease("agent:a", ScopeSet(["src/engine/x"])))
    assert table.grant(narrower) == first
    assert table.release("agent:a") == narrower and table.release("agent:a") is None
    assert repr(table) == "LeaseTable(1 leases)"


def test_a_narrower_lease_belongs_to_its_own_holder():
    lead = WriteLease("agent:lead", ScopeSet(["src", "docs"]))
    worker = WriteLease("agent:worker", ScopeSet(["src/a", "tests"]))
    assert lead.attenuate(worker) == WriteLease("agent:worker", ScopeSet(["src/a"]))
    assert worker.attenuate(lead) == WriteLease("agent:lead", ScopeSet(["src/a"]))
    # A lease says what it covers, whether a table holds it or not.
    table = LeaseTable()
    assert lead.covers("src/x") and not table.permits("agent:lead", "src/x")


def test_a_table_has_an_identity_and_no_copy():
    table = LeaseTable()
    for clone in (copy.copy, copy.deepcopy, pickle.dumps):
        with pytest.raises(TypeError):
            clone(table)
    assert table != LeaseTable()
    with pytest.raises(TypeError):
        type("Table", (LeaseTable,), {})


def test_a_full_table_refuses_and_keeps_what_it_has():
    table = LeaseTable()
    for index in range(256):
        table.grant(WriteLease(f"agent:{index}", ScopeSet([f"d{index}"])))
    with pytest.raises(WolvesError) as refused:
        table.grant(WriteLease("agent:late", ScopeSet(["late"])))
    assert refused.value.code == "table_full" and not isinstance(refused.value, ValueError)
    with pytest.raises(LeaseConflict):
        table.grant(WriteLease("agent:late", ScopeSet(["d0"])))
    assert table.grant(WriteLease("agent:0", ScopeSet(["moved"]))).scopes.scopes == ("d0",)
    assert len(table.leases) == 256


@pytest.mark.parametrize(
    ("scope", "code"),
    [
        ("", "empty"),
        ("a" * 1025, "too_long"),
        ("/".join(["a"] * 65), "too_many_segments"),
        ("a//b", "empty_segment"),
        ("/etc/passwd", "empty_segment"),
        ("a/", "empty_segment"),
        ("a/../b", "dot_segment"),
        ("a\\b", "invalid_character"),
        ("a\0b", "invalid_character"),
        ("a" * 256, "segment_too_long"),
        ("a./b", "trailing_dot_or_space"),
        ("\udcff", "not_unicode"),
    ],
)
def test_names_that_are_not_canonical_are_refused(scope, code):
    for build in (lambda: ScopeSet([scope]), lambda: ScopeSet(["/"]).covers(scope)):
        with pytest.raises(InvalidInput) as refused:
            build()
        assert refused.value.code == code
        assert "passwd" not in str(refused.value)


def test_long_text_is_refused_before_it_is_encoded(not_encoded):
    for call in (
        lambda text: ScopeSet([text]),
        lambda text: WriteLease(text, ScopeSet()),
        lambda text: ScopeSet(["/"]).covers(text),
        LeaseTable().release,
    ):
        assert not_encoded(call) == "too_long"


def test_no_argument_names_a_stranger(stranger, unnamed):
    table, everything = LeaseTable(), ScopeSet(["/"])
    for call in (table.grant, table.release, everything.covers, everything.attenuate):
        unnamed(call, stranger)
    unnamed(table.permits, "a", stranger)
    unnamed(WriteLease, "a", stranger)


def test_sets_are_bounded():
    assert len(ScopeSet(f"d{index}" for index in range(64)).scopes) == 64
    with pytest.raises(InvalidInput) as refused:
        ScopeSet(f"d{index}" for index in itertools.count())
    assert refused.value.code == "too_many"
    # Two sets within the limit can meet in more, and nothing is dropped to fit.
    left = ScopeSet([f"a/{index}" for index in range(33)] + ["b"])
    right = ScopeSet(["a"] + [f"b/{index}" for index in range(32)])
    with pytest.raises(InvalidInput) as refused:
        left.attenuate(right)
    assert refused.value.code == "too_many"
    fewer = ScopeSet(right.scopes[:-1])
    assert len(left.attenuate(fewer).scopes) == 64
    with pytest.raises(TypeError):
        ScopeSet("src")
    with pytest.raises(TypeError):
        WriteLease("a", ["src"])


def test_tables_leave_nothing_behind(steady):
    table = LeaseTable()
    held, wanted = (WriteLease(holder, ScopeSet(["src"])) for holder in ("a", "b"))
    table.grant(held)

    def work():
        table.grant(held)
        with pytest.raises(LeaseConflict):
            table.grant(wanted)
        table.leases

    steady(work, table, held, wanted)
