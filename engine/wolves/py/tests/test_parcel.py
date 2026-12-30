"""A value stays with its lineage, and comes out only after a trail has risen to that."""

import contextlib
import copy
import gc
import json
import pickle
import subprocess
import sys
import weakref

import pytest

import wolves
from wolves import DataClassification, Integrity, Spoor, WolvesError
from wolves.lineage import Lineage, Parcel, Trail

WEB = Lineage(DataClassification.PUBLIC, Integrity.UNTRUSTED, ["web"])
MAIL = Lineage(DataClassification.CONFIDENTIAL, Integrity.TRUSTED, ["mail"])
BOTH = WEB.join(MAIL)
SECRET = "sk-proj-1"


def pristine():
    return Trail(Lineage.PRISTINE)


class Leaky(Exception):
    """As many a library does, it repeats what it was given."""


def leak(value):
    raise Leaky(value)


def test_to_open_it_raises_the_trail():
    trail = pristine()
    page = Parcel(WEB, SECRET)
    assert page.lineage == WEB and trail.current == Lineage.PRISTINE
    assert page.open(trail) is SECRET
    assert trail.current == WEB
    # It can be read again, also by others.
    assert page.open(trail) is SECRET and trail.current == WEB
    assert Parcel(MAIL, None).open(trail) is None and trail.current == BOTH


def test_nothing_opens_it_without_a_trail_that_has_names():
    page = Parcel(WEB, SECRET)
    for wrong in (None, WEB, page, wolves.Trail(Spoor.PRISTINE)):
        with pytest.raises(TypeError, match=r"^expected a wolves\.lineage\.Trail"):
            page.open(wrong)
    with pytest.raises(TypeError) as refused:
        page.open()
    assert SECRET not in str(refused.value)


def test_it_shows_its_lineage_and_nothing_else():
    page = Parcel(BOTH, SECRET)
    assert repr(page) == str(page) == f"{page}" == "Parcel(confidential, untrusted, 2 source(s))"
    assert repr(Parcel(Lineage.TOP, 1)) == "Parcel(restricted, untrusted, every source)"
    # Whether there is a value is for whoever opens it.
    assert repr(page.map(leak)) == repr(page)
    public = {name for name in dir(page) if not name.startswith("_")}
    assert public == {"lineage", "map", "open", "raised", "zip"}
    for name in ("value", "held", "parcel", "_value", "__dict__", "__wrapped__"):
        with pytest.raises(AttributeError):
            getattr(page, name)
    assert SECRET not in "".join(str(getattr(page, name)) for name in dir(page))


def test_it_is_not_compared_nor_copied_nor_written():
    page, same = Parcel(WEB, SECRET), Parcel(WEB, SECRET)
    # As for any object without a value: it is equal to itself alone.
    assert page == page and page != same and page != SECRET and len({page, same}) == 2
    with pytest.raises(TypeError):
        page < same
    for write in (copy.copy, copy.deepcopy, pickle.dumps, json.dumps, bytes, len, iter):
        with pytest.raises(TypeError) as refused:
            write(page)
        assert SECRET not in str(refused.value)
    for name, value in (("lineage", Lineage.PRISTINE), ("value", 1)):
        with pytest.raises(AttributeError):
            setattr(page, name, value)
    with pytest.raises(TypeError):
        type("Open", (Parcel,), {})


def test_work_on_it_keeps_every_lineage_that_went_in():
    page, letter = Parcel(WEB, "a page"), Parcel(MAIL, "a letter")
    assert page.map(len).lineage == WEB and page.map(len).open(pristine()) == 6
    assert page.raised(MAIL).lineage == BOTH and page.raised(MAIL).open(pristine()) == "a page"
    both = page.zip(letter)
    assert both.lineage == letter.zip(page).lineage == BOTH
    assert both.open(pristine()) == ("a page", "a letter")
    assert page.zip(page).map(lambda pair: pair[0] is pair[1]).open(pristine())
    # None of that changed the ones that it started from.
    assert (page.lineage, letter.lineage) == (WEB, MAIL)
    for f in (None, "len", 1):
        with pytest.raises(TypeError):
            page.map(f)


def test_what_an_agent_says_has_the_lineage_of_its_trail():
    lead, worker = pristine(), Trail(MAIL)
    Parcel(WEB, None).open(worker)
    answer = Parcel(worker.current, SECRET)
    assert answer.lineage == BOTH and lead.current == Lineage.PRISTINE
    assert answer.open(lead) is SECRET and lead.current == BOTH
    # What to hand on is a choice of the agent, and so it goes with a lineage like any other.
    page = Parcel(WEB, "a page")
    chosen, reader = Parcel(MAIL, page), pristine()
    assert chosen.open(reader) is page and reader.current == MAIL
    assert page.open(reader) == "a page" and reader.current == BOTH


def failure(parcel, trail=None):
    """The error that `open` raises. Nothing of an exception of the work is in it."""
    with pytest.raises(WolvesError) as raised:
        parcel.open(trail or pristine())
    error = raised.value
    assert type(error) is WolvesError and error.code == "work_failed"
    assert vars(error) == {"code": "work_failed"} and str(error).startswith("the function given to")
    assert error.__cause__ is None and error.__context__ is None
    return error


def test_a_failure_leaves_a_parcel_without_a_value():
    calls = []
    failed = Parcel(WEB, SECRET).map(leak)
    assert SECRET not in repr(failed) and failed.lineage == WEB
    # Nothing is left to work on, and nobody is told so.
    after = failed.map(calls.append).raised(MAIL)
    assert calls == [] and after.lineage == BOTH
    trail = pristine()
    error = failure(after, trail)
    # By then the trail had risen.
    assert trail.current == BOTH
    # Each reader gets an error of their own, because Python adds to one wherever it passes.
    assert failure(after) is not error
    fine = Parcel(MAIL, 1)
    for pair in (failed.zip(fine), fine.zip(failed)):
        assert pair.lineage == BOTH
        failure(pair)


def test_a_reason_that_is_returned_stays_in_the_parcel():
    def number(text):
        try:
            return int(text), None
        except ValueError:
            return None, f"not a number: {text}"

    trail = pristine()
    try:
        raise LookupError("of the caller")
    except LookupError:
        parcel = Parcel(WEB, SECRET).map(number)
    assert SECRET not in repr(parcel) and trail.current == Lineage.PRISTINE
    # Two plain values, which refer to nothing else.
    assert parcel.open(trail) == (None, f"not a number: {SECRET}") and trail.current == WEB


def test_why_an_exception_must_not_be_returned():
    def number(text):
        try:
            return int(text)
        except ValueError as error:
            return error

    mine = LookupError("of the caller")
    try:
        raise mine
    except LookupError:
        parcel = Parcel(WEB, SECRET).map(number)
    # The lineage is that of the page, and says nothing of the other one. The documentation warns of it.
    assert parcel.lineage == WEB and parcel.open(pristine()).__context__ is mine


class Hostile(Exception):
    """Whatever is asked of it, it answers with an exception that shows the value."""

    def fail(self, *_):
        raise Leaky(SECRET)

    __context__ = __cause__ = __traceback__ = __class__ = __dict__ = args = property(fail, fail)
    __setattr__ = __getattribute__ = __eq__ = __bool__ = __str__ = __repr__ = __hash__ = fail


def test_nothing_of_an_exception_gets_out_of_map():
    alive = weakref.WeakSet()

    class Kept(Exception):
        def __init__(self, value):
            super().__init__(value)
            alive.add(self)

    def chained(value):
        try:
            leak(value)
        except Leaky as error:
            raise Kept(value) from error

    for kind in (Leaky, Hostile, Kept):

        def work(value):
            raise kind(value)

        failed = None
        # Not even pytest can show a hostile one.
        with contextlib.suppress(BaseException):
            failed = Parcel(WEB, SECRET).map(work)
        assert failed is not None, "it got out"
        failure(failed)
    failure(Parcel(WEB, SECRET).map(chained))
    gc.collect()
    assert not alive


def test_a_failure_does_not_touch_what_the_caller_handles():
    try:
        raise LookupError("of the caller")
    except LookupError as mine:
        failed = Parcel(WEB, SECRET).map(leak)
        assert sys.exc_info()[1] is mine and mine.__context__ is None
    failure(failed)


def test_what_is_no_error_of_the_value_goes_through():
    def stop(_):
        raise KeyboardInterrupt

    with pytest.raises(KeyboardInterrupt):
        Parcel(WEB, 1).map(stop)
    with pytest.raises(SystemExit):
        Parcel(WEB, 1).map(lambda _: sys.exit(1))


def test_work_may_open_another_one():
    trail = pristine()
    letter = Parcel(MAIL, "a letter")
    page = Parcel(WEB, "a page").map(lambda text: (text, letter.open(trail)))
    # The trail knows of the letter, and the lineage of the result does not. Rust would not compile this.
    assert trail.current == MAIL and page.lineage == WEB
    assert page.open(trail) == ("a page", "a letter") and trail.current == BOTH


def test_it_can_stand_in_an_annotation():
    alias = Parcel[str]
    assert (alias.__origin__, alias.__args__) == (Parcel, (str,))
    assert alias(WEB, "a page").lineage == WEB


def test_a_cycle_is_collected():
    class Node:
        pass

    for hold in (lambda node: Parcel(WEB, node), lambda node: Parcel(WEB, node).map(leak)):
        node = Node()
        node.parcel = hold(node)
        gone = weakref.ref(node)
        del node
        gc.collect()
        assert gone() is None


def test_parcels_leave_nothing_behind(steady):
    value, trail = object(), pristine()
    page, letter = Parcel(WEB, value), Parcel(MAIL, value)

    def work():
        Parcel(trail.current, page.zip(letter).raised(BOTH).map(list)).open(trail).open(trail)
        failed = page.map(leak)
        for parcel in (failed, failed.zip(letter), letter.zip(failed), failed.map(len)):
            with pytest.raises(WolvesError):
                parcel.open(trail)

    steady(work, value, trail, page, letter, WEB)


def test_parcels_within_parcels_are_dropped():
    # Before 3.14, Python itself would overflow the stack with some 40,000.
    code = """if True:
        from wolves.lineage import Lineage, Parcel

        class Last:
            def __del__(self):
                # Whatever runs meanwhile can drop some too.
                Parcel(Lineage.PRISTINE, Parcel(Lineage.PRISTINE, None))
                print("the last one")

        value = Last()
        for index in range(200_000):
            value = Parcel(Lineage.PRISTINE, value)
            if index == 100_000:
                kept = value
        del value
        print("dropped down to the one that is kept")
        del kept
        print("dropped")
    """
    run = subprocess.run([sys.executable, "-c", code], capture_output=True, timeout=60)
    lines = ["dropped down to the one that is kept", "the last one", "dropped"]
    assert (run.returncode, run.stdout.decode().splitlines()) == (0, lines)
