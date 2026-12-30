"""Whether something may go to a tool is asked in one place, together with the sending."""

import asyncio
import contextlib
import copy
import gc
import inspect
import itertools
import json
import pickle
import re
import subprocess
import sys
import threading
import tracemalloc
import types
import warnings
import weakref
from collections.abc import Awaitable, Coroutine
from pathlib import Path

import pytest

from wolves import (
    BudgetCeiling,
    Capability,
    DataClassification,
    FlowDenied,
    Integrity,
    InvalidInput,
    PolicyGrant,
    PolicyRequest,
    Reach,
    ToolPolicy,
    WolvesError,
    evaluate_policy,
)
from wolves.affordance import Affordance, Means, Unsent
from wolves.lineage import Clearance, Lineage, Parcel, Trail

PUBLIC, INTERNAL, CONFIDENTIAL, RESTRICTED = (
    DataClassification.PUBLIC,
    DataClassification.INTERNAL,
    DataClassification.CONFIDENTIAL,
    DataClassification.RESTRICTED,
)
TRUSTED, UNTRUSTED = Integrity.TRUSTED, Integrity.UNTRUSTED
PRISTINE = Lineage.PRISTINE
NOTES = Lineage(PUBLIC, TRUSTED, ["notes"])
DIARY = Lineage(INTERNAL, TRUSTED, ["diary"])
PAYROLL = Lineage(INTERNAL, TRUSTED, ["payroll"])
WEB = Lineage(PUBLIC, UNTRUSTED, ["mail"])
SECRET = "sk-proj"
TOOL = "mail.send"


def grant(*capabilities, tools=(TOOL,), calls=None, egress=INTERNAL, most=8):
    return PolicyGrant(
        "agent",
        capabilities=capabilities or [Capability.TOOL_INVOKE, Capability.DATA_EGRESS],
        max_egress_classification=egress,
        tool_policy=ToolPolicy.allow_only(tools, max_arg_bytes=most),
        budget=BudgetCeiling(max_tool_calls=calls),
    )


def mail(client=None, **more):
    """Mail leaves the boundary, and must not have anything of the payroll."""
    accepts = Clearance(INTERNAL, UNTRUSTED, ["payroll"], Reach.EXTERNAL)
    return Means(TOOL, accepts, WEB, client, **more)


def at(lineage=PRISTINE):
    return Trail(lineage)


def here(trail=None, client=None):
    return mail(client).affords(grant(), trail or at(), 1)


def letter(text="hi", lineage=NOTES):
    return Parcel(lineage, text)


def later(function):
    """The same delivery, to be awaited."""

    async def deliver(client, text):
        await asyncio.sleep(0)
        return function(client, text)

    return deliver


def send(here, parcel, deliver):
    return here.send(parcel, deliver)


def send_async(here, parcel, deliver):
    async def agent():
        return await here.send_async(parcel, later(deliver))

    return asyncio.run(agent())


both = pytest.mark.parametrize("go", [send, send_async])


def unsent(go, here, parcel, deliver):
    with pytest.raises(Unsent) as raised:
        go(here, parcel, deliver)
    return raised.value


def never(*_):
    raise AssertionError("it was delivered")


def fail(*_):
    raise ValueError(SECRET)


def hand_back(*_):
    raise Unsent


def is_empty(answer):
    with pytest.raises(WolvesError) as raised:
        answer.open(at())
    return raised.value.code == "work_failed"


# What the kernel says.


@both
def test_an_answer_descends_from_the_letter_the_trail_and_the_tool(go):
    client, trail = object(), at(DIARY)
    answer = go(here(trail, client), letter("hello"), lambda *given: given)
    assert answer.lineage == NOTES.join(DIARY).join(WEB)
    # No trail has risen, before somebody opens the answer.
    assert trail.current == DIARY
    given = answer.open(trail)
    assert given[0] is client and given[1] == "hello" and trail.current == answer.lineage


def test_it_goes_if_the_policy_and_the_clearance_let_it():
    """The parts are asked here by hand, as a host had to do."""
    capabilities = (Capability.TOOL_INVOKE, Capability.DATA_EGRESS)
    grants = [
        grant(*some, tools=[tool], calls=2, egress=egress)
        for some in (capabilities[:1], capabilities[1:], capabilities)
        for tool in (TOOL, "notes.add")
        for egress in (PUBLIC, CONFIDENTIAL)
    ]
    lineages = [PRISTINE, NOTES, PAYROLL, Lineage(RESTRICTED, UNTRUSTED, None)]
    tools = [
        Clearance(level, trust, barred, reach)
        for level, trust in ((INTERNAL, TRUSTED), (RESTRICTED, UNTRUSTED))
        for barred in ([], ["payroll"])
        for reach in (Reach.LOCAL, Reach.EXTERNAL)
    ]
    went = 0

    def ask(accepts, agent, lineage, size, call):
        request = PolicyRequest(
            [Capability.TOOL_INVOKE],
            lineage.confidentiality,
            accepts.reach == Reach.EXTERNAL,
            tool_name=TOOL,
            tool_arg_bytes=size,
            tool_call_count=call,
        )
        policy = evaluate_policy(agent, request).violations
        try:
            accepts.admit(lineage)
        except FlowDenied as denied:
            return policy, denied.violations, str(denied)
        return policy, (), None

    for accepts, agent, read, call in itertools.product(tools, grants, lineages, (1, 2, 3)):
        means, trail = Means(TOOL, accepts, WEB, None), at(read)
        policy, flow, _ = ask(accepts, agent, read, 0, call)
        way = means.affords(agent, trail, call)
        assert (way.is_open, way.policy, way.flow) == (not policy and not flow, policy, flow)
        # Without a parcel, what is sent has the lineage of the trail.
        for own, text in itertools.product([None, *lineages], ("", "\u00e9" * 4, b"nine byte")):
            judged = own.join(read) if own else read
            size = len(text.encode() if isinstance(text, str) else text)
            policy, flow, denied = ask(accepts, agent, judged, size, call)
            way = means.affords(agent, trail, call)
            try:
                answer = way.send(Parcel(own, text) if own else text, lambda _, text: text)
            except Unsent as error:
                assert (error.policy, error.flow, error.is_handed_back) == (policy, flow, False)
                assert error.parcel.lineage == judged and error.parcel.open(at()) is text
                reasons = [*map(str, policy), *([denied] if denied else [])]
                assert reasons and str(error) == f"unsent: {'; '.join(reasons)}"
            else:
                assert policy == flow == () and answer.lineage == judged.join(WEB)
                assert answer.open(at()) is text
                went += 1
    assert went > 100


def test_a_tool_can_require_more_than_to_be_called():
    accepts = Clearance(INTERNAL, UNTRUSTED, [], Reach.LOCAL)
    invoke, write = Capability.TOOL_INVOKE, Capability.STORAGE_WRITE
    cases = [([], [invoke], True), ([], [write], False), ([write], [invoke], False)]
    cases += [([write], [write], False), (iter([write, invoke]), [invoke, write], True)]
    for requires, has, is_open in cases:
        means = Means(TOOL, accepts, PRISTINE, None, requires=requires)
        way = means.affords(grant(*has), at(), 1)
        assert way.is_open == is_open
        if not is_open:
            assert [violation.kind for violation in way.policy] == ["missing_capabilities"]
            unsent(send, way, letter(), never)
    for wrong in ([1], "storage_write", None, [write] * 9):
        with pytest.raises((TypeError, InvalidInput)):
            Means(TOOL, accepts, PRISTINE, None, requires=wrong)
    with pytest.raises(TypeError):
        Means(TOOL, accepts, PRISTINE, None, [write])


def test_a_name_that_no_policy_could_allow_is_refused(not_encoded):
    def build(name):
        return Means(name, Clearance.STRICTEST, PRISTINE, None)

    assert build("a" * 128).name == "a" * 128
    for name, code in (("", "invalid_tool_name"), ("two words", "invalid_tool_name")):
        with pytest.raises(InvalidInput) as refused:
            build(name)
        assert refused.value.code == code
    assert not_encoded(build) == "too_long"


def test_a_call_is_counted_from_one(ranged):
    ranged(lambda call: mail().affords(grant(), at(), call), 1, 2**32 - 1)
    for wrong in (True, 1.0, "1", None):
        with pytest.raises(TypeError):
            mail().affords(grant(), at(), wrong)


# Nothing goes stale.


def test_it_looks_at_the_trail_as_it_is():
    trail = at()
    way = here(trail)
    assert way.is_open and way.policy == way.flow == ()
    shown = repr(way)
    Parcel(PAYROLL, "...").open(trail)
    assert not way.is_open and [violation.kind for violation in way.flow] == ["barred_sources"]
    assert repr(way) != shown
    error = unsent(send, way, letter(), never)
    assert error.flow == way.flow and error.parcel.lineage == NOTES.join(PAYROLL)


@both
def test_a_delivery_can_use_everything_again(go):
    """Nothing of it is borrowed meanwhile."""
    trail = at()
    means = mail()
    way = means.affords(grant(), trail, 1)

    def deliver(_, text):
        assert way.is_open
        Parcel(PAYROLL, "...").open(trail)
        assert not way.is_open and way.flow
        unsent(send, means.affords(grant(), trail, 2), letter(), never)
        return means.affords(grant(), at(), 3).send(letter(), lambda *_: text)

    answer = go(way, letter(), deliver)
    # What was read afterwards cannot have been in the letter.
    assert trail.current == PAYROLL and answer.lineage == NOTES.join(WEB)
    assert answer.open(at()).open(at()) == "hi"


@both
def test_what_else_a_delivery_goes_by_is_in_the_lineage_if_the_letter_was_raised_by_it(go):
    other = Parcel(DIARY, "a note")
    way = here()

    def deliver(_, text):
        return text + other.open(at())

    # Nothing notices this, which is why the docs ask for the next.
    assert go(way, letter(), deliver).lineage == NOTES.join(WEB)
    raised = letter().raised(other.lineage)
    assert go(here(), raised, deliver).lineage == NOTES.join(DIARY).join(WEB)


# It is for one act.


@both
def test_a_second_act_is_refused(go):
    calls = []

    def deliver(*_):
        for again in (send, send_async) if go is send else (send,):
            with pytest.raises(WolvesError) as refused:
                again(way, letter(), calls.append)
            assert refused.value.code == "affordance_used"
        return "done"

    way = here()
    assert go(way, letter(), deliver).open(at()) == "done"
    closed = here(at(PAYROLL))
    unsent(go, closed, letter(), never)
    failed = here()
    assert is_empty(go(failed, letter(), fail))
    for used in (way, closed, failed):
        for again in (send, send_async):
            with pytest.raises(WolvesError) as refused:
                again(used, letter(), calls.append)
            assert type(refused.value) is WolvesError
            assert refused.value.code == "affordance_used"
        # It can still be looked at.
        assert used.is_open == (used is not closed)
    assert calls == []


def test_of_many_threads_one_gets_through():
    for _ in range(20):
        way, start, went, refused = here(), threading.Barrier(8), [], []

        def act():
            start.wait()
            try:
                way.send(letter(), lambda _, text: went.append(text))
            except WolvesError as error:
                refused.append(error.code)

        threads = [threading.Thread(target=act) for _ in range(8)]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()
        assert went == ["hi"] and refused == ["affordance_used"] * 7


@both
def test_what_an_agent_says_goes_without_a_parcel(go):
    trail, said = at(DIARY), "".join(["h", "i"])
    for text in (said, b"hi"):
        answer = go(here(trail), text, lambda _, text: text)
        assert answer.lineage == DIARY.join(WEB) and answer.open(at()) is text
        back = unsent(go, here(trail), text, hand_back)
        assert back.is_handed_back and back.parcel.lineage == DIARY
        assert back.parcel.open(at()) is text
        assert text == b"hi" or not is_bare(back, text)
    # It counts as it is when it goes, and not when the coroutine is made.
    call = here(trail).send_async("hi", later(never))
    trail.raise_(PAYROLL)
    with pytest.raises(Unsent) as raised:
        call.send(None)
    assert raised.value.parcel.lineage == DIARY.join(PAYROLL)


@both
def test_a_wrong_argument_does_not_use_it_up(go, stranger):
    class Text(str):
        pass

    class Bytes(bytes):
        pass

    way, expected = here(), "expected an exact str or bytes, or a Parcel of one"
    wrongs = (None, 1, stranger, NOTES, ["hi"], bytearray(b"hi"), Text("hi"), Bytes(b"hi"))
    for wrong in wrongs:
        for method in (way.send, way.send_async):
            with pytest.raises(TypeError, match=f"^{expected}"):
                method(wrong, never)
    for wrong in (None, "len", stranger):
        for method in (way.send, way.send_async):
            with pytest.raises(TypeError, match="^expected a callable"):
                method(letter(), wrong)

    for wrong in wrongs:
        with pytest.raises(TypeError) as refused:
            go(way, letter(wrong), never)
        assert str(refused.value) == expected
    for wrong in (f"{SECRET}\ud800", letter(f"{SECRET}\ud800")):
        with pytest.raises(InvalidInput) as refused:
            go(way, wrong, never)
        assert refused.value.code == "not_unicode" and SECRET not in str(refused.value)
        assert refused.value.__context__ is None and refused.value.__cause__ is None
    assert go(way, letter(), lambda *_: "done").open(at()) == "done"


# What does not go.


def test_a_letter_counts_as_utf8_and_is_not_encoded_for_good(not_encoded):
    assert here().send(letter("\u00e9" * 4), lambda _, text: text).open(at()) == "\u00e9" * 4
    for text in ("\u00e9" * 5, "\U0001f43a" * 3, b"nine byte"):
        error = unsent(send, here(), letter(text), never)
        assert [violation.kind for violation in error.policy] == ["tool_args_too_large"]
    size = json.loads(error.policy[0].to_json())["actual_bytes"]
    assert size == 9
    # Not even one that is short enough to be encoded at all.
    for characters in (1_000_000, 3_000_000):
        not_encoded(lambda text: unsent(send, here(), letter(text), never), characters)


def test_a_text_that_no_policy_allows_is_not_encoded_at_all():
    most = 1 << 20
    with pytest.raises(InvalidInput):
        grant(most=most + 1)

    def way():
        return mail().affords(grant(most=most), at(), 1)

    assert way().send(letter("a" * most), lambda _, text: len(text)).open(at()) == most
    short, long = "\u00e9" * most, "\u00e9" * 8 * most
    cases = [(short, 2 * most), (long, most + 1), ("a" * (most + 1), most + 1)]
    # Nobody looks into such a text, so nothing in it is noticed.
    cases += [(long + "\ud800", most + 1), (b"a" * (most + 7), most + 7)]
    for text, size in cases:
        tracemalloc.start()
        try:
            error = unsent(send, way(), letter(text), never)
            peak = tracemalloc.get_traced_memory()[1]
        finally:
            tracemalloc.stop()
        assert [json.loads(violation.to_json()) for violation in error.policy] == [
            {"kind": "tool_args_too_large", "actual_bytes": size, "max_bytes": most}
        ]
        assert error.parcel.open(at()) is text
        assert peak > 2 * most if text is short else peak < most // 4


@both
def test_what_did_not_go_is_unsent(go):
    trail = at(PAYROLL.join(Lineage(CONFIDENTIAL, UNTRUSTED, [SECRET])))
    text = f"{SECRET} of the letter"
    error = unsent(go, here(trail), letter(text), never)
    assert type(error) is Unsent and isinstance(error, WolvesError)
    assert error.code == "unsent" and not error.is_handed_back
    assert set(vars(error)) == {"code", "parcel", "policy", "flow", "is_handed_back"}
    # The very object, with the lineage that was judged.
    assert error.parcel.open(at()) is text and error.parcel.lineage == NOTES.join(trail.current)
    kinds = [violation.kind for violation in (*error.policy, *error.flow)]
    assert kinds == [
        "classification_exceeds_egress_ceiling",
        "confidential_egress_requires_masking",
        "tool_args_too_large",
        "confidentiality_above_clearance",
        "barred_sources",
    ]
    reasons = "; ".join(map(str, error.flow))
    reasons = "; ".join([*map(str, error.policy), f"flow denied: {reasons}"])
    assert str(error) == f"unsent: {reasons}"
    assert SECRET not in str(error) and "payroll" not in str(error)
    # That is all that it says, and it has nothing of the parcel or its lineage.
    assert repr(error) == f"Unsent({str(error)!r})"
    assert error.__context__ is None and error.__cause__ is None


class Local:
    """Something in the frame of a delivery."""


def is_bare(error, text):
    """Whether whoever has the exception gets to the letter without a parcel."""
    trace = error.__traceback__
    while trace:
        if "tests" not in trace.tb_frame.f_code.co_filename or trace.tb_frame.f_code.co_name == "deliver":
            if any(value is text for value in trace.tb_frame.f_locals.values()):
                return True
        trace = trace.tb_next
    return error.__context__ is not None or error.__cause__ is not None or text in f"{error!r} {error}"


@both
def test_a_delivery_can_hand_the_letter_back(go):
    alive = weakref.WeakSet()

    class Mine(Unsent):
        def __init__(self):
            alive.add(self)

    def deliver(_, text):
        frame = Local()
        alive.add(frame)
        try:
            raise ValueError(text)
        except ValueError as error:
            raise kind from error

    text = "".join(["la", "ter"])
    for kind in (Unsent, Mine):
        error = unsent(go, here(at(DIARY)), letter(text), deliver)
        assert type(error) is Unsent and error.is_handed_back
        assert error.policy == error.flow == ()
        assert str(error) == "unsent: the delivery handed it back"
        assert repr(error) == f"Unsent({str(error)!r})"
        # It has not met the tool, so there is nothing of that in the lineage.
        assert error.parcel.lineage == NOTES.join(DIARY) and error.parcel.open(at()) is text
        # Neither the one of the delivery nor its frames are left.
        assert error.__context__ is None and error.__cause__ is None
        trace, names = error.__traceback__, []
        while trace:
            names.append(trace.tb_frame.f_code.co_name)
            trace = trace.tb_next
        assert "deliver" not in names
        gc.collect()
        assert not alive
        assert not is_bare(error, text)
    # So it may go later, as it is.
    assert go(here(), error.parcel, lambda _, text: text).open(at()) is text


def test_what_the_caller_handles_stays_theirs():
    mine = LookupError("of the caller")
    for deliver in (hand_back, fail):
        try:
            raise mine
        except LookupError:
            with contextlib.suppress(Unsent):
                here().send(letter(), deliver)
            assert sys.exc_info()[1] is mine and mine.__context__ is None


# An `Unsent` of another `send`. A delivery does not know the lineage of its letter, so it says the highest.


def refused_inside(trail=PAYROLL):
    """What an inner `send` raises."""
    with pytest.raises(Unsent) as raised:
        here(at(trail)).send(letter("nine byte", Lineage.TOP), never)
    return raised.value


@both
def test_what_another_send_refused_keeps_its_reasons_and_its_lineage(go):
    def deliver(_, text):
        return here(at(PAYROLL)).send(Parcel(lineage, text * 5), never)

    for lineage in (Lineage.TOP, PRISTINE):
        error = unsent(go, here(at(DIARY)), letter(), deliver)
        inner = unsent(send, here(at(PAYROLL)), Parcel(lineage, "hi" * 5), never)
        assert error.policy == inner.policy != () and error.flow == inner.flow != ()
        assert str(error) == str(inner) and not error.is_handed_back
        assert error.parcel.lineage == inner.parcel.lineage.join(NOTES).join(DIARY)
        # It is the letter of this one that comes back.
        assert error.parcel.open(at()) == "hi"


@both
def test_what_another_delivery_handed_back_is_handed_back(go):
    def deliver(_, text):
        return here(at(DIARY)).send(Parcel(PRISTINE, text), hand_back)

    error = unsent(go, here(), letter(), deliver)
    assert error.is_handed_back and str(error) == "unsent: the delivery handed it back"
    assert error.parcel.lineage == NOTES.join(DIARY)


@both
def test_who_reports_an_unsent_raises_the_trail_by_its_lineage(go):
    """What another `send` judged is neither in the lineage of the parcel that was sent nor in `emits`."""
    ran = []

    def deliver(_, text):
        ran.append(text)
        return here(at(PAYROLL)).send(letter("other"), never)

    sent, session = letter(), at(NOTES)
    error = unsent(go, here(session), sent, deliver)
    # This does not say that the delivery never ran.
    assert ran == ["hi"] and not error.is_handed_back
    assert PAYROLL.join(sent.lineage).join(WEB) != sent.lineage.join(WEB)
    session.raise_(error.parcel.lineage)
    assert session.current == NOTES.join(PAYROLL)


def test_the_guidance_names_that_lineage():
    """It is text only, and each of these is read without the others."""
    package = Path(__file__).parents[1]
    stubs = (package / "python" / "wolves" / "_native.pyi").read_text(encoding="utf-8")
    readme = (package / "README.md").read_text(encoding="utf-8")
    for text in (Affordance.send.__doc__, stubs, readme):
        assert "`unsent.parcel.lineage`" in text


class Hostile(Unsent):
    """Whatever is asked of it, it answers with an exception that shows the letter."""

    fail = property(fail)
    parcel = policy = flow = is_handed_back = code = args = __dict__ = __class__ = fail
    __context__ = __cause__ = __traceback__ = fail
    __str__ = __repr__ = __eq__ = __hash__ = __bool__ = __getattribute__ = __setattr__ = fail


def kinds(path, name):
    """The variants of the violations in the source of the kernel."""
    enum = {"policy": "PolicyViolation", "flow": "FlowViolation"}[name]
    source = (Path(__file__).parents[2] / "src" / f"{path}.rs").read_text(encoding="utf-8")
    body = re.search(rf"^pub enum {enum} {{\n(.*?)^}}", source, re.MULTILINE | re.DOTALL)[1]
    return re.findall(r"^    ([A-Z]\w+)", body, re.MULTILINE)


def test_a_changed_unsent_is_read_with_care():
    def raised(**changes):
        error = refused_inside()
        for name, value in changes.items():
            setattr(error, name, value)

        def deliver(*_):
            raise error

        return unsent(send, here(), letter(), deliver)

    class Tuple(tuple):
        pass

    whole = refused_inside()
    more = Tuple((*whole.policy, *whole.flow))
    for wrong in (None, 1, SECRET, [*more], more, {}, (SECRET,), (None, 1), Local(), Unsent):
        assert raised(policy=wrong).policy == () and raised(policy=wrong).flow == whole.flow
        assert raised(flow=wrong).flow == () and raised(flow=wrong).policy == whole.policy
        nothing = raised(policy=wrong, flow=wrong, parcel=wrong, args=(SECRET,), code=wrong)
        assert nothing.is_handed_back and nothing.code == "unsent"
        assert nothing.parcel.lineage == NOTES
        assert str(nothing) == "unsent: the delivery handed it back"
    # Of a tuple, those of the right type count.
    assert raised(policy=(SECRET, *whole.policy, *whole.flow)).policy == whole.policy
    assert raised(flow=(SECRET, *whole.flow)).flow == whole.flow
    # Neither what it says of itself nor its text is believed.
    told = raised(is_handed_back=True, args=(SECRET,), code=SECRET)
    assert not told.is_handed_back and str(told) == str(whole) and told.code == "unsent"

    # The kernel names each kind once, so a longer tuple is none of its own.
    for name, path in (("policy", "policy/decision"), ("flow", "lineage/clearance")):
        (one,), most = getattr(whole, name)[-1:], len(kinds(path, name))
        for count in (1, most, most + 1):
            changed = getattr(raised(**{name: (one,) * count}), name)
            assert changed == ((one,) * count if count <= most else ())

    def hostile(*_):
        raise Hostile

    error = unsent(send, here(), letter(), hostile)
    assert error.is_handed_back and error.parcel.lineage == NOTES

    class Interrupted(Unsent):
        @property
        def policy(self):
            raise KeyboardInterrupt

    def interrupted(*_):
        raise Interrupted

    with pytest.raises(KeyboardInterrupt):
        here().send(letter(), interrupted)


@both
def test_reasons_without_their_parcel_can_descend_from_anything(go):
    class Shy(Unsent):
        parcel = property(fail)

    def lost(error):
        del error.parcel

    def wrong(error):
        error.parcel = SECRET

    def shy(error):
        moved = Shy()
        moved.policy, moved.flow = error.policy, error.flow
        return moved

    whole = refused_inside()
    for change in (lost, wrong, shy):
        for kept in (("policy", "flow"), ("policy",), ("flow",), ()):

            def deliver(*_):
                error = refused_inside()
                for name in {"policy", "flow"} - {*kept}:
                    setattr(error, name, ())
                raise change(error) or error

            error = unsent(go, here(), letter(), deliver)
            assert error.policy == (whole.policy if "policy" in kept else ())
            assert error.flow == (whole.flow if "flow" in kept else ())
            assert error.parcel.lineage == (Lineage.TOP if kept else NOTES)


def test_a_changed_unsent_of_any_size_is_not_copied():
    """By the memory of the process, because Python does not see what Rust allocates."""
    pytest.importorskip("resource")
    code = """if True:
        import resource, sys
        from wolves import *
        from wolves.affordance import Means, Unsent
        from wolves.lineage import *

        clean, barred = Lineage.PRISTINE, ["payroll"]
        accepts = Clearance(DataClassification.PUBLIC, Integrity.UNTRUSTED, barred, Reach.LOCAL)
        read = Lineage(DataClassification.PUBLIC, Integrity.TRUSTED, barred)
        means = Means("a", accepts, clean, None)

        def refused(deliver, capabilities, lineage):
            grant = PolicyGrant(
                "agent", capabilities=capabilities, tool_policy=ToolPolicy.allow_only(["a"])
            )
            try:
                means.affords(grant, Trail(lineage), 1).send(Parcel(clean, "hi"), deliver)
            except Unsent as unsent:
                return unsent

        def deliver(*_):
            raise long

        def peak():
            return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss

        whole, long = refused(print, [], read), Unsent()
        assert len(whole.policy) == len(whole.flow) == 1
        long.policy, long.flow = whole.policy * 1_000_000, whole.flow * 1_000_000
        before = peak()
        assert refused(deliver, [Capability.TOOL_INVOKE], clean).is_handed_back
        grown = (peak() - before) * (1 if sys.platform == "darwin" else 1024)
        assert grown < 4_000_000, grown
        print("done")
    """
    run = subprocess.run([sys.executable, "-c", code], capture_output=True, timeout=60)
    assert (run.returncode, run.stdout) == (0, b"done\n"), run.stderr[-600:]


# What goes wrong after the tool was touched.


@both
def test_an_error_of_the_tool_is_an_answer(go):
    alive = weakref.WeakSet()

    class Kept(Exception):
        pass

    def deliver(_, text):
        frame, error = Local(), kind(text)
        alive.add(frame)
        with contextlib.suppress(TypeError):
            alive.add(error)
        raise error

    for kind in (Kept, OSError, WolvesError, FlowDenied, AssertionError, MemoryError):
        answer = go(here(at(DIARY)), letter(), deliver)
        assert answer.lineage == NOTES.join(DIARY).join(WEB) and is_empty(answer)
        gc.collect()
        assert not alive


@both
def test_what_is_no_error_of_the_tool_goes_through(go):
    for kind in (KeyboardInterrupt, SystemExit, GeneratorExit, asyncio.CancelledError):

        def deliver(*_):
            raise kind

        with pytest.raises(kind):
            go(here(), letter(), deliver)


@both
def test_a_letter_without_a_value_is_not_delivered(go):
    lost, calls = letter(SECRET).map(fail), []
    # Not `never`, whose error would be dropped.
    answer = go(here(at(DIARY)), lost, lambda *given: calls.append(given))
    assert calls == [] and answer.lineage == NOTES.join(DIARY).join(WEB) and is_empty(answer)
    # Nor can it be handed back. Whoever sees that there is an answer has read something, which its lineage says.
    kept = go(here(at(DIARY)), lost, hand_back)
    assert kept.lineage == answer.lineage and is_empty(kept)
    assert unsent(go, here(at(DIARY)), letter(""), hand_back).is_handed_back
    # No text shows that it is missing.
    fine = go(here(at(DIARY)), letter(""), lambda *_: None)
    assert repr(answer) == repr(fine)
    error, other = (unsent(go, here(at(PAYROLL)), it, never) for it in (lost, letter("")))
    assert str(error) == str(other) and repr(error.parcel) == repr(other.parcel)
    assert not error.is_handed_back and is_empty(error.parcel)


# A delivery that is awaited.


@contextlib.contextmanager
def no_warning():
    """Python warns of a coroutine that nobody awaited when that is dropped."""
    with warnings.catch_warnings(record=True) as seen:
        warnings.simplefilter("always")
        yield
        gc.collect()
    assert [str(warning.message) for warning in seen] == []


@types.coroutine
def old_style(*_):
    yield
    return "old"


class Plain:
    """An awaitable that has neither `close` nor, in its iterator, `throw`."""

    def __init__(self, *_):
        pass

    def __await__(self):
        return iter(["one", "two"])


def test_send_refuses_an_awaitable():
    async def deliver(*_):
        raise AssertionError("it ran")

    class Closes(Plain):
        def close(self):
            closed.append(self)

    closed = []
    for wrong in (deliver, Plain, Closes):
        way, made = here(), wrong()
        with pytest.raises(TypeError, match="`send_async`") as refused:
            way.send(letter(), lambda *_: made)
        assert refused.value.__context__ is None
        with pytest.raises(WolvesError):
            way.send(letter(), never)
        # It is as it was, for it can belong to somebody.
        assert wrong is not deliver or inspect.getcoroutinestate(made) == inspect.CORO_CREATED
        assert closed == []
        if wrong is deliver:
            made.close()

    class Lies:
        __class__ = property(fail)

    # Whatever else it returns is the answer. That a generator can be awaited shows only in its code.
    for answer in (Lies(), old_style()):
        assert here().send(letter(), lambda *_: answer).open(at()) is answer


def test_send_leaves_a_coroutine_alone_that_somebody_waits_for():
    async def agent():
        async def work():
            try:
                await go_on.wait()
                return "done"
            finally:
                ended.append(True)

        go_on, ended, running = asyncio.Event(), [], work()
        task = asyncio.create_task(running)
        # First it has not begun yet, and then it waits.
        for _ in range(2):
            with pytest.raises(TypeError, match="`send_async`"):
                here().send(letter(), lambda *_: running)
            await asyncio.sleep(0)
        # Nor does `send_async` end it, which cannot await it a second time.
        assert is_empty(await here().send_async(letter(), lambda *_: running))
        assert ended == [] and not task.done()
        go_on.set()
        assert await task == "done"
        # Nor is one touched that is over.
        with pytest.raises(TypeError, match="`send_async`"):
            here().send(letter(), lambda *_: running)

    with no_warning():
        asyncio.run(agent())


def test_only_a_generator_that_await_takes_passes_for_one():
    class Looks:
        gi_code = old_style.__code__

    def plain(*_):
        yield

    for wrong in (Looks(), plain()):
        with pytest.raises(TypeError, match="returned no awaitable"):
            here().send_async(letter(), lambda *_: wrong).send(None)
    assert [*played(here().send_async(letter(), old_style), [("send", None)] * 2)][-1][-1] == "old"


def test_send_async_refuses_a_plain_function():
    class Own:
        def __init__(self):
            self.__await__ = never

    class Hides(Plain):
        __await__ = None

    async def agent():
        for wrong in ("done", None, SECRET, [1], Own(), (text for text in "ab")):
            with pytest.raises(TypeError, match="`send`") as refused:
                await here().send_async(letter(), lambda *_: wrong)
            assert SECRET not in str(refused.value) and refused.value.__context__ is None
        # What only `await` can refuse is an error like any other.
        assert is_empty(await here().send_async(letter(), lambda *_: Hides()))

    asyncio.run(agent())


def test_nothing_happens_before_it_is_awaited():
    calls, trail = [], at()
    way = here(trail)

    async def deliver(_, text):
        calls.append(text)
        return text

    # As of every coroutine.
    with pytest.warns(RuntimeWarning, match="^coroutine 'send_async' was never awaited$"):
        way.send_async(letter("never"), deliver)
        here(at(PAYROLL)).send_async(letter(), deliver)
        gc.collect()
    with no_warning():
        closed = way.send_async(letter("closed"), deliver)
        closed.close()
        closed.close()
        thrown = way.send_async(letter("thrown"), deliver)
        with pytest.raises(ValueError):
            thrown.throw(ValueError)
        started = way.send_async(letter(1), deliver)
        with pytest.raises(TypeError):
            started.send(None)
        for over in (closed, thrown, started):
            with pytest.raises(RuntimeError, match="cannot reuse"):
                over.send(None)
    assert calls == [] and way.is_open

    async def agent():
        Parcel(DIARY, "...").open(trail)
        return await way.send_async(letter("hi"), deliver)

    # The trail counts as it is then.
    assert asyncio.run(agent()).lineage == NOTES.join(DIARY).join(WEB) and calls == ["hi"]


def test_which_of_two_calls_is_started_tells_the_tool_nothing():
    """A call that was judged first and started later would be a yes that somebody holds."""
    calls, trail, means = [], at(), mail()

    async def deliver(_, text):
        calls.append(text)

    async def agent():
        yes = means.affords(grant(), trail, 1).send_async(letter("yes"), deliver)
        no = means.affords(grant(), trail, 2).send_async(letter("no"), deliver)
        secret = Parcel(PAYROLL, True).open(trail)
        with pytest.raises(Unsent) as raised:
            await (yes if secret else no)
        (no if secret else yes).close()
        assert raised.value.flow and raised.value.parcel.lineage == NOTES.join(PAYROLL)

    asyncio.run(agent())
    assert calls == []


def test_the_first_step_judges_calls_and_starts():
    trail, order = at(), []

    async def deliver(client, text):
        order.append((client, text))
        order.append(await old_style())
        return text

    call = here(trail, "client").send_async(letter(), deliver)
    assert order == []
    assert call.send(None) is None and order == [("client", "hi")]
    # From here on, the agent can read on.
    Parcel(PAYROLL, "...").open(trail)
    with pytest.raises(StopIteration) as stop:
        call.send(None)
    assert order[1:] == ["old"]
    assert stop.value.value.lineage == NOTES.join(WEB) and stop.value.value.open(at()) == "hi"


def test_it_can_be_awaited_once():
    async def agent(call):
        return await call

    call = here().send_async(letter(), old_style)
    first, second = agent(call), agent(call)
    first.send(None)
    with pytest.raises(RuntimeError, match="being awaited already"):
        second.send(None)
    with pytest.raises(StopIteration) as stop:
        first.send(None)
    assert stop.value.value.open(at()) == "old"
    with pytest.raises(RuntimeError, match="cannot reuse already awaited coroutine"):
        agent(call).send(None)


def test_what_waits_goes_on_whatever_the_agent_reads():
    """If the host stopped a call because of that, the tool could tell what was read."""
    trail, means, touched = at(), mail(), []

    async def agent():
        ready = asyncio.Event()

        async def deliver(_, text):
            await ready.wait()
            touched.append(text)
            return text

        calls = [
            means.affords(grant(), trail, call).send_async(letter(text), deliver)
            for call, text in ((1, "one"), (2, "two"))
        ]
        tasks = [asyncio.create_task(call) for call in calls]
        await asyncio.sleep(0)
        assert touched == []
        Parcel(PAYROLL, "...").open(trail)
        assert not means.affords(grant(), trail, 3).is_open
        ready.set()
        return await asyncio.gather(*tasks)

    answers = asyncio.run(agent())
    assert touched == ["one", "two"] == [answer.open(at()) for answer in answers]
    # The lineage that was judged at the start, and nothing of what was read since.
    assert [answer.lineage for answer in answers] == [NOTES.join(WEB)] * 2


def test_two_pending_calls_of_one_affordance():
    calls = []

    async def deliver(_, text):
        calls.append(text)

    async def agent():
        way = here()
        first, second = (way.send_async(letter(text), deliver) for text in ("first", "second"))
        await second
        with pytest.raises(WolvesError) as refused:
            await first
        assert refused.value.code == "affordance_used"
        for over in (first, second):
            with pytest.raises(RuntimeError, match="cannot reuse already awaited coroutine"):
                await over

    asyncio.run(agent())
    assert calls == ["second"]


def test_nothing_keeps_what_was_awaited():
    """An `Unsent` has the frame of the coroutine in its traceback, and so whatever that still holds."""
    alive = weakref.WeakSet()

    class Awaited:
        def __init__(self, _, text):
            self.text = text
            alive.add(self)

        def __await__(self):
            yield
            raise Unsent(self.text)

    async def agent():
        await here().send_async(letter(), Awaited)

    with pytest.raises(Unsent) as raised:
        asyncio.run(agent())
    gc.collect()
    assert raised.value.is_handed_back and not alive


def test_an_error_before_there_is_an_awaitable():
    async def agent():
        assert is_empty(await here().send_async(letter(), fail))
        with pytest.raises(Unsent) as raised:
            await here().send_async(letter(), hand_back)
        assert raised.value.is_handed_back and raised.value.__context__ is None

    asyncio.run(agent())

    def interrupt(*_):
        raise KeyboardInterrupt

    with pytest.raises(KeyboardInterrupt):
        here().send_async(letter(), interrupt).send(None)


def test_asyncio_takes_it_as_a_coroutine():
    async def echo(_, text):
        await asyncio.sleep(0.001)
        return text

    async def agent():
        calls = [here().send_async(letter(text), echo) for text in "abcd"]
        assert all(isinstance(call, (Awaitable, Coroutine)) for call in calls)

        async def wrapper(call):
            return await call

        first = asyncio.create_task(calls[0])
        second = asyncio.create_task(wrapper(calls[1]))
        third = asyncio.wait_for(calls[2], 5)
        answers = await asyncio.gather(first, second, third, calls[3])
        assert [answer.open(at()) for answer in answers] == list("abcd")

        async def future(_, text):
            return await asyncio.get_running_loop().run_in_executor(None, text.upper)

        assert (await here().send_async(letter(), future)).open(at()) == "HI"
        task = asyncio.ensure_future(echo(None, "task"))
        assert (await here().send_async(letter(), lambda *_: task)).open(at()) == "task"

    asyncio.run(agent())
    assert asyncio.run(here().send_async(letter(), echo)).open(at()) == "hi"


def test_a_call_can_be_cancelled():
    seen = []

    async def waits(_, text):
        seen.append("started")
        try:
            await asyncio.sleep(60)
        except asyncio.CancelledError:
            seen.append("told")
            raise

    async def returns(_, text):
        try:
            await asyncio.sleep(60)
        except asyncio.CancelledError:
            return "half done"

    async def goes_back(_, text):
        try:
            await asyncio.sleep(60)
        except asyncio.CancelledError:
            raise Unsent

    async def agent():
        way = here()
        with pytest.raises(asyncio.TimeoutError):
            await asyncio.wait_for(way.send_async(letter(), waits), 0.01)
        assert seen == ["started", "told"] and way.is_open
        for deliver, outcome in ((waits, asyncio.CancelledError), (goes_back, Unsent)):
            task = asyncio.create_task(here().send_async(letter(), deliver))
            await asyncio.sleep(0)
            task.cancel()
            with pytest.raises(outcome) as raised:
                await task
        assert raised.value.is_handed_back
        task = asyncio.create_task(here().send_async(letter(), returns))
        await asyncio.sleep(0)
        task.cancel()
        assert (await task).open(at()) == "half done"
        # Before the first step, nothing is told and nothing is used up.
        seen.clear()
        way = here()
        task = asyncio.create_task(way.send_async(letter(), waits))
        task.cancel()
        with pytest.raises(asyncio.CancelledError):
            await task
        assert seen == [] and way.send(letter(), lambda *_: 1).open(at()) == 1

    asyncio.run(agent())


class Failed:
    """There is no answer."""


def played(call, moves):
    """What each move comes to, until it is over."""
    for name, *given in moves:
        try:
            came = getattr(call, name)(*given)
            # Since 3.13, `close` returns an answer. Whoever closes does not wait for one.
            yield name, None if name == "close" else came
        except StopIteration as stop:
            answer = stop.value
            if isinstance(answer, Parcel):
                try:
                    answer = answer.open(at())
                except WolvesError:
                    answer = Failed
            yield name, "returns", answer
        except BaseException as error:
            yield name, type(error), str(error)


async def reference(deliver):
    """What `send_async` is compared with: a coroutine that awaits the same."""
    try:
        return await deliver(None, "hi")
    except Exception:
        return Failed


def test_it_does_as_a_coroutine_does():
    async def patient(*_):
        with contextlib.suppress(asyncio.CancelledError, ValueError):
            await old_style()
        return await old_style()

    async def stubborn(*_):
        for resists in (True, False):
            try:
                while True:
                    await old_style()
            except BaseException:
                if not resists:
                    raise

    async def cleans_up(*_):
        try:
            await old_style()
        finally:
            await old_style()

    async def breaks(*_):
        try:
            await old_style()
        finally:
            raise OSError(SECRET)

    async def interrupts(*_):
        try:
            await old_style()
        finally:
            raise KeyboardInterrupt

    async def at_once(*_):
        return "done"

    class NoIterator:
        def __init__(self, *_):
            pass

        def __await__(self):
            return 1

    moves = [
        ("send", None),
        ("send", 1),
        ("throw", ValueError("thrown")),
        ("throw", ValueError),
        ("throw", ValueError, "thrown"),
        ("throw", ValueError, ("two", "words")),
        ("throw", asyncio.CancelledError, asyncio.CancelledError("thrown"), None),
        # A cancellation that says why, and no `ValueError`.
        ("throw", asyncio.CancelledError, ValueError("thrown")),
        ("throw", GeneratorExit()),
        ("close",),
    ]
    deliveries = [patient, stubborn, cleans_up, breaks, interrupts, at_once]
    deliveries += [old_style, Plain, NoIterator]
    with warnings.catch_warnings():
        # The older form of `throw`, and what `reference` leaves behind.
        warnings.simplefilter("ignore")
        for deliver in deliveries:
            for script in itertools.product(moves, repeat=3):
                calls = here().send_async(letter(), deliver), reference(deliver)
                ours, theirs = (list(played(call, script)) for call in calls)
                assert ours == theirs, (deliver, script)
                for call in calls:
                    with contextlib.suppress(BaseException):
                        call.close()


def test_a_cancellation_that_says_why_is_not_lost():
    call = here().send_async(letter(), old_style)
    call.send(None)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        with pytest.raises(asyncio.CancelledError) as raised:
            call.throw(asyncio.CancelledError, ValueError("why"))
    assert type(raised.value.args[0]) is ValueError


def test_two_deliveries_cannot_share_a_coroutine():
    """The second would get what the first one waits for, with a lineage of its own."""

    async def work():
        await old_style()
        return "of the first"

    def begin(lineage, shared):
        return here(at(lineage)).send_async(letter(), lambda *_: shared)

    def outcomes(first, second):
        first.send(None)
        return [list(played(call, [("send", None)])) for call in (second, first)]

    shared, native = work(), work()
    ours = outcomes(begin(PRISTINE, shared), begin(DIARY, shared))
    assert ours == outcomes(reference(lambda *_: native), reference(lambda *_: native))
    assert ours == [[("send", "returns", Failed)], [("send", "returns", "of the first")]]


def test_await_decides_what_can_be_awaited():
    class NoClass(Plain):
        """`isinstance` raises for it."""

        __class__ = property(fail)

    class Static:
        @staticmethod
        def __await__():
            return iter(["one", "two"])

    class Generator:
        """A coroutine is no iterator, not even one that is a generator."""

        @types.coroutine
        def __await__(self):
            yield "one"

    script = [("send", None)] * 3
    for thing, goes in ((NoClass(), True), (Static(), True), (Generator(), False)):
        calls = here().send_async(letter(), lambda *_: thing), reference(lambda *_: thing)
        ours, theirs = (list(played(call, script)) for call in calls)
        assert ours == theirs and (ours[0] == ("send", "one")) == goes


def compared(thing, moves=3):
    """What becomes of `thing` if a delivery returns it, once it is what a native `await` makes of it."""
    calls = here().send_async(letter(), lambda *_: thing), reference(lambda *_: thing)
    ours, theirs = (list(played(call, [("send", None)] * moves)) for call in calls)
    assert ours == theirs
    return ours


def test_what_a_metaclass_has_is_not_for_the_instances():
    ran = []

    class Meta(type):
        def __await__(cls):
            return iter(["one", "two"])

        def __getattribute__(cls, name):
            ran.append(name)
            return super().__getattribute__(name)

        __mro__ = __dict__ = property(lambda cls: ran.append("a property"))

    class Thing(metaclass=Meta):
        def close(self):
            ran.append("closed")

    thing = Thing()
    ran.clear()
    # An ordinary answer: nobody closes it, and nothing foreign runs to find that out.
    assert here().send(letter(), lambda *_: thing).open(at()) is thing and ran == []
    with pytest.raises(TypeError, match="`send`"):
        here().send_async(letter(), lambda *_: thing).send(None)
    assert ran == []
    # It is the class that can be awaited.
    assert compared(Thing)[0] == ("send", "one")
    with pytest.raises(TypeError, match="`send_async`"):
        here().send(letter(), lambda *_: Thing)


def test_what_only_the_instances_show_is_found():
    class OnInstances:
        def __get__(self, instance, owner):
            if instance is None:
                raise AttributeError
            return lambda: iter(["one", "two"])

    class Shown:
        __await__ = OnInstances()

    assert compared(Shown())[0] == ("send", "one")
    with pytest.raises(TypeError, match="`send_async`"):
        here().send(letter(), lambda *_: Shown())


def test_a_name_in_a_class_shows_nothing():
    on = []

    class Name(str):
        __hash__ = str.__hash__

        def __eq__(self, other):
            if on:
                raise ValueError("hi")
            return str.__eq__(self, other)

    thing = type("Thing", (), {Name("__await__"): None})()
    on.append(True)
    assert here().send(letter(), lambda *_: thing).open(at()) is thing
    with pytest.raises(TypeError, match="`send`"):
        here().send_async(letter(), lambda *_: thing).send(None)


def test_a_special_method_that_is_none():
    closed = []

    class Hides(Plain):
        __await__ = None

        def close(self):
            closed.append(self)

    # So a class says that it has none.
    hides = Hides()
    assert here().send(letter(), lambda *_: hides).open(at()) is hides and closed == []
    # `await` finds it and cannot call it, which is an error like any other.
    assert compared(hides, 1) == [("send", "returns", Failed)]


@pytest.mark.parametrize("known", ["{}", "{'Exception': LookupError}"], ids=["none", "another"])
def test_the_builtins_of_the_first_caller_do_not_matter(known):
    """A function that was made with builtins of its own passes them on to whatever it runs."""
    code = f"""if True:
        import types
        from wolves import *
        from wolves.affordance import Means, Unsent
        from wolves.lineage import *

        clean = Lineage.PRISTINE
        accepts = Clearance(DataClassification.PUBLIC, Integrity.UNTRUSTED, [], Reach.LOCAL)
        grant = PolicyGrant(
            "agent", capabilities=[Capability.TOOL_INVOKE], tool_policy=ToolPolicy.allow_only(["a"])
        )
        means = Means("a", accepts, clean, None)

        async def fails(_, text):
            raise ValueError(text)

        async def goes_back(*_):
            raise Unsent

        @types.coroutine
        def old_style(_, text):
            return text
            yield

        def plain(_, text):
            return text

        def end(deliver, known):
            here = means.affords(grant, Trail(clean), 1)
            scope = dict(__builtins__=known, here=here, letter=Parcel(clean, "hi"), deliver=deliver)
            exec("call = here.send_async(letter, deliver)", scope)
            try:
                exec("call.send(None)", scope)
            except StopIteration as stop:
                try:
                    return stop.value.open(Trail(clean))
                except WolvesError as error:
                    return error.code
            except (Unsent, TypeError) as error:
                return type(error).__name__

        for known in ({known}, __builtins__.__dict__):
            print(*(end(deliver, known) for deliver in (fails, goes_back, old_style, plain)))
    """
    run = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, timeout=10)
    assert run.returncode == 0, run.stderr[-600:]
    assert run.stdout.splitlines() == ["work_failed Unsent hi TypeError"] * 2


def test_what_is_closed_while_it_waits_shows_nothing(monkeypatch):
    seen = []
    monkeypatch.setattr(sys, "unraisablehook", seen.append)

    def ended(call):
        call.send(None)
        call.close()
        gc.collect()

    def begin(deliver):
        return here().send_async(letter(SECRET), deliver)

    # Even if somebody else has what it waits for.
    kept = old_style()
    ended(begin(lambda *_: kept))
    assert inspect.getgeneratorstate(kept) == inspect.GEN_CLOSED

    async def breaks(_, text):
        try:
            await old_style()
        finally:
            raise OSError(text)

    async def plain():
        await breaks(None, SECRET)

    ended(begin(breaks))
    assert seen == []
    # An ordinary coroutine shows it, to whoever closes it or to the hook.
    with contextlib.suppress(OSError):
        ended(plain())
        assert SECRET in str(seen.pop().exc_value)

    async def goes_back(_, text):
        try:
            await old_style()
        finally:
            raise Unsent(text)

    # Whoever closes it is told that it did not go.
    with pytest.raises(Unsent) as raised:
        ended(begin(goes_back))
    assert raised.value.is_handed_back and not is_bare(raised.value, SECRET)
    assert seen == []


def test_what_is_dropped_while_it_waits_is_over():
    ended = []

    async def deliver(*_):
        try:
            await old_style()
        finally:
            ended.append(True)

    def alone(call):
        pass

    def in_a_cycle(call):
        node = Local()
        node.held = (node, call)

    for drop in (alone, in_a_cycle):
        call = here().send_async(letter(), deliver)
        call.send(None)
        drop(call)
        del call
        gc.collect()
    assert ended == [True, True]


def deliveries(kept):
    """Each way in which a delivery can end, with something in its frame that leads back to the call."""

    def local(calls):
        thing = Local()
        thing.calls = calls
        kept.append(weakref.ref(thing))
        return thing

    def raises_later(error, calls):
        async def deliver(*_):
            thing = local(calls)
            await old_style()
            raise error(thing) if error is OSError else error

        return deliver

    def raises_at_once(error, calls):
        def deliver(*_):
            thing = local(calls)
            raise error(thing) if error is OSError else error

        return deliver

    def answers(_, calls):
        async def deliver(*_):
            await old_style()
            return local(calls)

        return deliver

    def answers_with_an_error(_, calls):
        def deliver(*_):
            thing = local(calls)
            try:
                raise OSError(thing)
            except OSError as error:
                caught = error

            async def later():
                await old_style()
                return caught

            return later()

        return deliver

    return [
        (raises_later, OSError),
        (raises_later, Unsent),
        (raises_at_once, OSError),
        (raises_at_once, Unsent),
        (answers, None),
        (answers_with_an_error, None),
    ]


@pytest.mark.filterwarnings("ignore:coroutine .* was never awaited:RuntimeWarning")
@pytest.mark.parametrize("which", range(6))
def test_a_call_that_is_interrupted_at_any_line_leaves_nothing_behind(which):
    """Such as by Ctrl-C. What the call holds then can lead back to it."""

    def interrupted(at_line):
        def trace(frame, event, _):
            if frame.f_code.co_filename != "<wolves.affordance>":
                return None
            if event == "line":
                lines.append(frame.f_lineno)
                if len(lines) == at_line:
                    raise KeyboardInterrupt
            return trace

        kept, lines, calls = [], [], []
        make, error = deliveries(kept)[which]
        calls.append(here().send_async(letter(), make(error, calls)))
        before = sys.gettrace()
        sys.settrace(trace)
        try:
            calls[0].send(None)
            calls[0].send(None)
        except (StopIteration, Unsent, KeyboardInterrupt):
            pass
        finally:
            sys.settrace(before)
        del calls
        gc.collect()
        assert [ref() for ref in kept] == [None] * len(kept), lines
        return len(lines)

    count = interrupted(0)
    assert count >= 3
    for at_line in range(1, count + 1):
        interrupted(at_line)


def test_what_send_async_returns_shows_nothing():
    async def deliver(client, text):
        await old_style()

    for said in (letter(SECRET), SECRET):
        call = here(client=SECRET).send_async(said, deliver)
        for _ in range(2):
            shown = {repr(call), *(str(getattr(call, name)) for name in dir(call))}
            # Some logs show the variables of a frame.
            shown |= {repr(value) for value in call.cr_frame.f_locals.values()}
            assert not any(SECRET in text for text in shown)
            call.send(None) if not call.cr_await else call.close()


# The two classes.


def test_they_have_an_identity_and_no_copy():
    means = mail(SECRET)
    way = means.affords(grant(), at(), 1)
    for one, same in ((means, mail(SECRET)), (way, means.affords(grant(), at(), 1))):
        assert one == one and one != same and len({one, same}) == 2
        for write in (copy.copy, copy.deepcopy, pickle.dumps, json.dumps):
            with pytest.raises(TypeError) as refused:
                write(one)
            assert SECRET not in str(refused.value)
        with pytest.raises(TypeError):
            type("More", (type(one),), {})
        for name in ("name", "is_open", "handle", "more"):
            with pytest.raises(AttributeError):
                setattr(one, name, 1)
    with pytest.raises(TypeError):
        Affordance()


def test_they_show_neither_the_handle_nor_a_name():
    accepts = Clearance(INTERNAL, TRUSTED, [SECRET], Reach.EXTERNAL)
    means = Means(f"{SECRET}-a", accepts, WEB, f"{SECRET}-b")
    way = means.affords(grant(), at(Lineage(CONFIDENTIAL, UNTRUSTED, [SECRET])), 1)
    assert repr(means) == str(means) == "Means { reach: External, .. }"
    assert repr(way).startswith("Affordance { means: Means { reach: External, .. }, policy: [")
    assert SECRET not in repr(way)
    assert (means.name, means.accepts, means.emits) == (f"{SECRET}-a", accepts, WEB)
    public = {name for name in dir(means) if not name.startswith("_")}
    assert public == {"accepts", "affords", "emits", "name"}
    public = {name for name in dir(way) if not name.startswith("_")}
    assert public == {"flow", "is_open", "policy", "send", "send_async"}
    for name in {*dir(means), *dir(way)} - {"name", "accepts"}:
        for one in (means, way):
            assert SECRET not in str(getattr(one, name, None))


def test_they_can_stand_in_an_annotation():
    for cls in (Means, Affordance):
        alias = cls[str]
        assert (alias.__origin__, alias.__args__) == (cls, (str,))
    alias = Means[str]
    assert alias(TOOL, Clearance.STRICTEST, PRISTINE, "client").name == TOOL


def is_left(kind):
    """Asked in this way, because a weak reference is gone even if what it refers to could not be freed."""
    gc.collect()
    return any(type(thing) is kind for thing in gc.get_objects())


def test_a_cycle_is_collected():
    async def deliver(node, _):
        await old_style()

    def waiting(node):
        call = here(client=node).send_async(letter(), deliver)
        call.send(None)
        return call

    def loop(node):
        class Loop:
            def __await__(self):
                return iter((node.call,))

        node.call = here().send_async(letter(), lambda *_: Loop())
        return node.call.send(None)

    holds = [
        lambda node: mail(node),
        lambda node: here(client=node),
        lambda node: here().send_async(letter(), lambda *_: node),
        lambda node: here().send_async(Parcel(NOTES, node), deliver),
        lambda node: here(client=node).send_async(letter(), deliver),
        waiting,
        loop,
    ]
    with warnings.catch_warnings():
        # Some were never awaited.
        warnings.simplefilter("ignore")
        for hold in holds:
            node = Local()
            node.held = hold(node)
            assert is_left(Local)
            del node
            assert not is_left(Local)


def test_they_leave_nothing_behind(steady):
    client, text, trail, means = object(), "".join(["a ", "text"]), at(), mail(object())
    parcel, closed, lost = letter(text), at(PAYROLL), letter().map(fail)

    async def deliver(client, text):
        await old_style()
        return client, text

    def play(sending):
        try:
            while True:
                sending.send(None)
        except StopIteration as stop:
            return stop.value

    def work():
        means = mail(client)
        way = means.affords(grant(), trail, 1)
        assert way.is_open and not means.affords(grant(), closed, 1).is_open
        way.send(parcel, lambda *given: given).open(at())
        play(here(client=client).send_async(parcel, deliver)).open(at())
        play(here().send_async(lost, deliver))
        here().send(parcel, fail)
        for trail_, function in ((trail, hand_back), (closed, never)):
            with contextlib.suppress(Unsent):
                here(trail_).send(parcel, function)
            with contextlib.suppress(Unsent):
                play(here(trail_).send_async(parcel, lambda *given: function(*given)))
        refused = deliver(client, text)
        with contextlib.suppress(TypeError):
            here().send(parcel, lambda *_: refused)
        refused.close()
        waits = here().send_async(parcel, deliver)
        waits.send(None)
        with contextlib.suppress(KeyboardInterrupt):
            waits.throw(KeyboardInterrupt)
        waits = here().send_async(parcel, deliver)
        waits.send(None)
        waits.close()

    steady(work, client, text, trail, closed, parcel, means)


def test_an_interpreter_ends_with_calls_under_way():
    code = """if True:
        import asyncio
        from wolves import *
        from wolves.affordance import Means
        from wolves.lineage import *

        accepts = Clearance(
            DataClassification.PUBLIC, Integrity.UNTRUSTED, [], Reach.LOCAL
        )
        grant = PolicyGrant(
            "agent", capabilities=[Capability.TOOL_INVOKE], tool_policy=ToolPolicy.allow_only(["a"])
        )

        async def deliver(client, text):
            await asyncio.Event().wait()

        def begin():
            means = Means("a", accepts, Lineage.PRISTINE, object())
            way = means.affords(grant, Trail(Lineage.PRISTINE), 1)
            return way.send_async(Parcel(Lineage.PRISTINE, "hi"), deliver)

        async def agent():
            tasks = [asyncio.create_task(begin()) for _ in range(3)]
            await asyncio.sleep(0)
            return tasks

        loop = asyncio.new_event_loop()
        tasks, unstarted = loop.run_until_complete(agent()), begin()
        print("done")
    """
    run = subprocess.run([sys.executable, "-c", code], capture_output=True, timeout=60)
    assert (run.returncode, run.stdout) == (0, b"done\n")
    assert b"panic" not in run.stderr


LONG = {
    # Python drops what an object holds by recursion. 3.14 looks at the stack, and before that nothing did.
    "means": "Means('a', accepts, clean, last)",
    "affordances": "Means('a', accepts, clean, last).affords(grant, trail, 1)",
    "unstarted calls": "here().send_async(letter, last.close if last else print)",
    "calls and means": "Means('a', accepts, clean, last).affords(grant, trail, 1).send_async(letter, print)",
    "means and parcels": "Parcel(clean, Means('a', accepts, clean, last))",
}


@pytest.mark.parametrize("link", [*LONG.values(), None], ids=[*LONG, "calls that await each other"])
def test_a_long_chain_does_not_overflow_the_stack(link):
    code = f"""if True:
        import asyncio, sys
        from wolves import *
        from wolves.affordance import Means, Unsent
        from wolves.lineage import *

        sys.unraisablehook = lambda _: None
        clean = Lineage.PRISTINE
        accepts = Clearance(
            DataClassification.PUBLIC, Integrity.UNTRUSTED, [], Reach.LOCAL
        )
        grant = PolicyGrant(
            "agent", capabilities=[Capability.TOOL_INVOKE], tool_policy=ToolPolicy.allow_only(["a"])
        )
        trail, letter, last = Trail(clean), Parcel(clean, "hi"), None
        here = lambda: Means("a", accepts, clean, None).affords(grant, trail, 1)
        if {link is None}:
            async def end():
                return "end"

            last = end()
            for _ in range(100_000):
                last = here().send_async(letter, lambda client, text, inner=last: inner)

            async def agent(call):
                return await call

            # Too deep for Python, which an ordinary coroutine learns from an error. Here that ends the
            # innermost call that could still begin, as every exception of a delivery does.
            answer = asyncio.run(agent(last))
            assert answer.lineage == clean
            del answer
        else:
            for _ in range(200_000):
                last = {link}
        del last
        print("done")
    """
    run = subprocess.run([sys.executable, "-W", "ignore", "-c", code], capture_output=True, timeout=60)
    assert (run.returncode, run.stdout) == (0, b"done\n"), run.stderr[-600:]
