"""A name has one spelling, and what somebody wrote is shown nowhere by accident."""

import copy
import json
import pickle

import pytest

from wolves import DataClassification, Integrity, InvalidInput, PolicyGrant
from wolves.gang import (
    AgentId,
    Answer,
    Barrier,
    Contents,
    GangEpoch,
    Incarnation,
    Prompt,
    Revision,
    Silence,
    TaskEnd,
    TaskId,
    TaskTitle,
)
from wolves.lineage import Lineage, Parcel, Trail

MOST = 2**64 - 1
LONGEST = "a" * 128
SECRET = "sk-proj-1"

# One name of each kind, and what is close to one and is none.
NAMES = {
    GangEpoch: ("E1", ["E0", "e1", "E1:", "1", "E"]),
    TaskId: ("E1:T1", ["E1:T0", "E0:T1", "E1:t1", "E1:B1", "E1:1", "E1", "T1", "E1:T1:T1"]),
    Barrier: ("E1:B1", ["E1:B0", "E0:B1", "E1:1", "E1:T1", "E1", "B1", "E1:B1:B1", "E1;B1"]),
    Revision: ("E1:0", ["E0:0", "E1:T1", "E1:", "E1", "E1:0:0"]),
    Incarnation: (
        "E1:ada:g1",
        ["E1:ada:g0", "E0:ada:g1", "E1:Ada:g1", "E1::g1", "E1:g1", "E1:ada", "E1:ada:1", "ada"],
    ),
}
TEXTS = (TaskTitle, Prompt, Answer, Contents)
WORDS = (TaskEnd, Silence)
ALL = [
    *(cls(name) for cls, (name, _) in NAMES.items()),
    AgentId("ada"),
    *(cls(SECRET) for cls in TEXTS),
    *(member for cls in WORDS for member in vars(cls).values() if isinstance(member, cls)),
]


def refusal(call, *args):
    """The code and the message of a refusal. Nothing of a secret is in it."""
    with pytest.raises(InvalidInput) as refused:
        call(*args)
    error = refused.value
    assert vars(error) == {"code": error.code}
    assert error.__cause__ is None and error.__context__ is None
    assert "proj" not in str(error) + repr(error)
    return error.code, str(error)


def written(value):
    """What somebody wrote, by the one property that gives it."""
    return value.data if isinstance(value, Contents) else value.text


@pytest.mark.parametrize("cls", [*NAMES, AgentId])
def test_a_name_is_its_text(cls):
    text = NAMES[cls][0] if cls in NAMES else "ada"
    name = cls(text)
    assert str(name) == f"{name}" == text and cls(str(name)) == name
    assert repr(name) == f'{cls.__name__}("{text}")' and eval(repr(name)) == name


def test_a_name_gives_its_parts():
    epoch = GangEpoch("E3")
    assert epoch.number == 3
    for cls, letter in ((TaskId, "T"), (Barrier, "B")):
        name = cls(f"E3:{letter}4")
        assert (name.epoch, name.number) == (epoch, 4)
    revision = Revision("E3:0")
    assert (revision.epoch, revision.count) == (epoch, 0) and Revision("E3:42").count == 42
    start = Incarnation("E3:ada:g2")
    assert (start.epoch, start.agent, start.generation) == (epoch, AgentId("ada"), 2)


def test_the_longest_name_of_each_kind_is_read():
    longest = [
        GangEpoch(f"E{MOST}"),
        TaskId(f"E{MOST}:T{MOST}"),
        Barrier(f"E{MOST}:B{MOST}"),
        Revision(f"E{MOST}:{MOST}"),
        Incarnation(f"E{MOST}:{LONGEST}:g{MOST}"),
    ]
    for name in longest:
        cls = type(name)
        assert cls(str(name)) == name
        like = NAMES[cls][0]
        for wrong in (f"{name}1", str(name).replace(str(MOST), str(MOST + 1))):
            assert refusal(cls, wrong) == ("not_a_name", f"this is not a name like {like}")
    assert [name.number for name in longest[:3]] == [MOST] * 3
    assert (longest[3].count, longest[4].generation) == (MOST, MOST)
    assert longest[4].agent == AgentId(LONGEST)


@pytest.mark.parametrize("cls", NAMES)
def test_a_name_has_one_spelling(cls):
    like, others = NAMES[cls]
    wrong = ["", f" {like}", f"{like} ", f"{like}\n", f"{like}\0", like.lower() + "x", *others]
    wrong += [like + "0" * length for length in (200, 256, 257, 100_000)]
    for at, digit in enumerate(like):
        if digit.isdigit():
            before, after = like[:at], like[at + 1 :]
            wrong += [f"{before}{other}{digit}{after}" for other in ("0", "+", "-", " ", "_")]
            wrong += [f"{before}{other}{after}" for other in ("", "x", "\u0661", "1" * 21)]
    for text in wrong:
        assert refusal(cls, text) == ("not_a_name", f"this is not a name like {like}"), text


def test_the_name_of_an_agent_is_no_path_and_no_address():
    for name in ("a", "0", "7-of-9", "a_b.c", "a..", "a-", LONGEST):
        assert str(AgentId(name)) == name
    for code in range(0x180):
        symbol = chr(code)
        plain = symbol in "abcdefghijklmnopqrstuvwxyz0123456789"
        for text, is_name in ((symbol, plain), (f"a{symbol}", plain or symbol in "._-")):
            if is_name:
                assert str(AgentId(text)) == text
            else:
                assert refusal(AgentId, text) == ("not_a_name", "this is not a name like ada")
    assert refusal(AgentId, "")[0] == "not_a_name"
    for text in (f"{LONGEST}a", "/" * 129, "\u00e9" * 128):
        assert refusal(AgentId, text)[0] == "too_long"


def test_an_agent_is_the_principal_of_its_grant():
    agent = AgentId("ada")
    assert PolicyGrant(str(agent)).principal == "ada"
    with pytest.raises(TypeError):
        PolicyGrant(agent)


@pytest.mark.parametrize(
    ("cls", "ordered"),
    [
        (GangEpoch, ["E2", "E9", "E10"]),
        (AgentId, ["7", "a", "a-", "a.", "a0", "a_", "aa", "b"]),
        (TaskId, ["E1:T2", "E1:T10", "E2:T1", "E10:T1"]),
        (Barrier, ["E1:B2", "E1:B10", "E2:B1", "E10:B1"]),
        (Revision, ["E1:0", "E1:2", "E1:10", "E2:0", "E10:0"]),
        (Incarnation, ["E1:ada:g2", "E1:ada:g10", "E1:bea:g1", "E2:ada:g1", "E10:ada:g1"]),
    ],
)
def test_names_are_in_the_order_of_their_parts(cls, ordered):
    names = [cls(text) for text in ordered]
    assert sorted(reversed(names)) == names
    for before, after in zip(names, names[1:]):
        assert before < after and before <= after and after > before and after >= before
        assert not (after < before or after <= before or before > after or before >= after)
    assert names[0] <= cls(ordered[0]) and names[0] >= cls(ordered[0])


def test_only_names_of_one_kind_have_an_order():
    for value in ALL:
        same = type(value) in (*NAMES, AgentId)
        for other in (*ALL, str(value), 1, None):
            if not (same and type(other) is type(value)):
                with pytest.raises(TypeError):
                    value < other
                with pytest.raises(TypeError):
                    value >= other


def test_values_are_equal_by_what_they_hold():
    assert len(set(ALL)) == len(ALL)
    for value in ALL:
        assert [other for other in ALL if other == value] == [value]
        text = value.value if type(value) in WORDS else SECRET
        text = text if type(value) in (*WORDS, *TEXTS) else str(value)
        again = type(value)(text)
        assert again == value and not again != value and hash(again) == hash(value)
        assert value != text and value != text.encode()
    assert TaskId("E1:T1") != TaskId("E1:T2") and TaskId("E1:T1") != TaskId("E2:T1")
    assert Prompt("a") != Prompt("b") and Contents("a") != Contents("b")
    ended = {TaskId("E1:T1"): TaskEnd.COMPLETED}
    assert ended[TaskId("E1:T1")] == TaskEnd("completed") and TaskId("E1:T2") not in ended


@pytest.mark.parametrize("value", ALL, ids=lambda value: type(value).__name__)
def test_a_value_is_its_own_copy_and_is_not_written(value):
    assert copy.copy(value) is value and copy.deepcopy([value])[0] is value
    # A name is stored as its `str`, and a text in the way that its host chooses.
    for write in (pickle.dumps, json.dumps, bytes, len, iter):
        with pytest.raises(TypeError) as refused:
            write(value)
        assert "proj" not in str(refused.value)
    assert not hasattr(value, "to_json") and not hasattr(type(value), "from_json")
    for name in ("epoch", "number", "text", "data", "value", "new"):
        with pytest.raises(AttributeError):
            setattr(value, name, 1)
    with pytest.raises(TypeError):
        type("Open", (type(value),), {})


@pytest.mark.parametrize("cls", TEXTS)
def test_a_text_shows_only_its_length(cls):
    value = cls(f"{SECRET}\u00e9")
    shown = f"{cls.__name__}(11 bytes)"
    assert repr(value) == str(value) == f"{value}" == "%s" % value == shown
    assert repr([value]) == f"[{shown}]"
    attribute = "data" if cls is Contents else "text"
    public = {name for name in dir(value) if not name.startswith("_")}
    assert public == {attribute}
    rest = [str(getattr(value, name)) for name in dir(value) if name != attribute]
    assert "proj" not in "".join(rest)


def test_a_text_is_kept_as_it_is():
    raw = "\ufeff  do this\r\n\tthen that\0 \n"
    assert Prompt(raw).text == Answer(raw).text == raw
    assert Contents(raw).data == Contents(raw.encode()).data == raw.encode()
    assert Contents(raw) == Contents(raw.encode())
    # The last one has the joiner of Persian, and the one before it that of emoji and a selector.
    for title in (
        " fix the build ",
        "a\u00a0b",
        "\U0001f3f3\ufe0f\u200d\U0001f308",
        "\u0645\u06cc\u200c\u062e\u0648\u0627\u0647\u0645",
    ):
        assert TaskTitle(title).text == title
    assert Answer("").text == "" and Contents("").data == Contents(b"").data == b""


@pytest.mark.parametrize(
    ("cls", "most"), [(TaskTitle, 256), (Prompt, 4096), (Answer, 131_072), (Contents, 1_048_576)]
)
def test_a_text_is_counted_in_bytes(cls, most):
    for longest in ("a" * most, "\u00e9" * (most // 2)):
        value = cls(longest)
        assert written(value) == (longest.encode() if cls is Contents else longest)
        assert repr(value) == f"{cls.__name__}({most} bytes)"
    for text in ("\u00e9" * (most // 2) + "a", "a" * (most + 1), "\u00e9" * most):
        assert refusal(cls, text)[0] == "too_long"
    more = f"{most + 1} bytes are more than the {most} allowed"
    assert refusal(cls, "\u00e9" * (most // 2) + "a") == ("too_long", more)
    if cls is Contents:
        # The length is looked at first.
        for last in (b"a", b"\xff"):
            assert refusal(cls, b"a" * most + last) == ("too_long", more)


@pytest.mark.parametrize(
    "blank",
    [
        "",
        " ",
        "\r\n\t",
        "\u00a0\u2003\u3000\u2028",
        "\0\x1b",
        "\u2800 ",
        " \ufe0f\u200c\n",
        "\u200b\ufeff",
        "\U000e0041\u202e",
        "\u3164",
    ],
)
def test_a_title_and_a_prompt_show_something(blank):
    for cls in (TaskTitle, Prompt):
        assert refusal(cls, blank) == ("blank", "nothing in the text shows")
    assert Answer(blank).text == blank and Prompt(f"{blank}.").text == f"{blank}."


@pytest.mark.parametrize(
    ("title", "code"),
    [
        *((f"{SECRET}{line}b", "not_one_line") for line in "\n\t\0\x1b\x7f\x85\u2028\u2029"),
        *((f"{SECRET}{one}b", "hidden_character") for one in "\u00ad\u200b\u202e\u2066\u3164"),
        (f"{SECRET}\u200b\n", "not_one_line"),
    ],
)
def test_a_title_is_one_line_and_hides_nothing(title, code):
    assert refusal(TaskTitle, title)[0] == code
    assert Prompt(title).text == Answer(title).text == title


def test_contents_are_utf_8():
    for raw in (b"\xff", b"\xc0\xaf", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xc3"):
        refused = refusal(Contents, SECRET.encode() + raw)
        assert refused == ("not_utf8", "the bytes are not UTF-8")


@pytest.mark.parametrize("cls", [*NAMES, AgentId, *TEXTS])
def test_text_that_python_alone_can_have_is_refused(cls, not_encoded):
    refused = ("not_unicode", "text has a lone surrogate")
    for text in (f"{SECRET}\udcff", "\ud800"):
        assert refusal(cls, text) == refused
    assert not_encoded(cls) == ("not_a_name" if cls in NAMES else "too_long")


@pytest.mark.parametrize("cls", [*NAMES, AgentId, *TEXTS, *WORDS])
def test_an_argument_is_an_exact_str(cls, stranger, unnamed):
    class Text(str):
        def __str__(self):
            raise AssertionError("it ran code of the caller")

        __len__ = encode = __eq__ = __hash__ = __str__

    good = NAMES[cls][0] if cls in NAMES else "failed" if cls in WORDS else "ada"
    value = cls(good)
    for wrong in (Text(good), value, 1, None, [good], bytearray(b"ada"), memoryview(b"ada")):
        with pytest.raises(TypeError, match="^expected an exact str") as refused:
            cls(wrong)
        assert "ada" not in str(refused.value)
    raw = type("Raw", (bytes,), {})(b"ada") if cls is Contents else good.encode()
    with pytest.raises(TypeError, match="^expected an exact str"):
        cls(raw)
    unnamed(cls, stranger)
    with pytest.raises(TypeError):
        cls()


def test_the_small_words():
    ends = [TaskEnd.COMPLETED, TaskEnd.FAILED, TaskEnd.CANCELLED]
    assert [end.value for end in ends] == ["completed", "failed", "cancelled"]
    reasons = [Silence.NOT_SENT, Silence.FAILED, Silence.UNUSABLE, Silence.LATE]
    assert [reason.value for reason in reasons] == ["not_sent", "failed", "unusable", "late"]
    for word in ends + reasons:
        assert type(word)(word.value) == word
    assert repr(Silence.NOT_SENT) == "Silence.NOT_SENT" and TaskEnd.FAILED != Silence.FAILED
    for cls in WORDS:
        for wrong in ("", "Failed", "FAILED", "failed ", SECRET):
            code, message = refusal(cls, wrong)
            assert (code, message) == ("unknown_name", f"not the name of a {cls.__name__}")


@pytest.mark.parametrize("cls", TEXTS)
def test_a_text_travels_in_a_parcel(cls):
    lineage = Lineage(DataClassification.CONFIDENTIAL, Integrity.UNTRUSTED, ["mail"])
    value = cls(SECRET)
    parcel, trail = Parcel(lineage, value), Trail(Lineage.PRISTINE)
    assert repr(parcel) == str(parcel) == "Parcel(confidential, untrusted, 1 source(s))"
    # Not even its length is told before a trail has risen.
    given = parcel.map(written)
    assert repr(given) == repr(parcel) and trail.current == Lineage.PRISTINE
    assert parcel.open(trail) is value and trail.current == lineage
    assert given.open(trail) == written(value)


def test_words_leave_nothing_behind(steady):
    start, prompt, data = Incarnation("E1:ada:g1"), Prompt(SECRET), SECRET.encode()

    def work():
        assert Incarnation(str(start)).agent == start.agent and start.epoch.number == 1
        assert Prompt(prompt.text) == prompt and Contents(data).data == data
        assert sorted([TaskId("E1:T2"), TaskId("E1:T1")])[0] < TaskId("E1:T2")
        for call in (lambda: TaskId(SECRET), lambda: TaskTitle("\n"), lambda: Contents(b"\xff")):
            with pytest.raises(InvalidInput):
                call()

    steady(work, start, prompt, data)
