import gc
import sys

import pytest

import wolves


@pytest.fixture
def steady():
    """Check that `work` leaves no object and no reference to `kept` behind."""

    def count(kept):
        gc.collect()
        return len(gc.get_objects()), [sys.getrefcount(value) for value in kept]

    def check(work, *kept):
        for _ in range(50):
            work()
        objects, references = count(kept)
        for _ in range(500):
            work()
        more, now = count(kept)
        assert now == references
        assert more - objects < 50

    return check


@pytest.fixture
def not_encoded():
    """Check that a call does not encode a long text, whose bytes CPython would keep."""

    def check(call, characters=3_000_000):
        text = "\u00e9" * characters
        size = sys.getsizeof(text)
        try:
            return call(text)
        except wolves.InvalidInput as refused:
            return refused.code
        finally:
            assert sys.getsizeof(text) == size

    return check


@pytest.fixture
def stranger():
    """An object of no known type, with a long name."""
    return type("sk-proj" * 10_000, (), {})()


@pytest.fixture
def unnamed(stranger):
    """Check that a call refuses the stranger without its name, unless Python itself refused it."""

    def check(call, *args, **keywords):
        with pytest.raises(TypeError) as refused:
            call(*args, **keywords)
        message = str(refused.value)
        if not message.endswith("object is not iterable"):
            assert "sk-proj" not in message
        assert len(message) < 300

    return check


@pytest.fixture
def ranged():
    """Check that a call accepts the integers from `least` to `most`, and states that range."""

    def check(build, least, most):
        build(least)
        build(most)
        for wrong in (least - 1, most + 1, -1, -(1 << 200), 1 << 200):
            with pytest.raises(wolves.InvalidInput) as refused:
                build(wrong)
            assert refused.value.code == "out_of_range"
            assert str(refused.value) == f"expected {least} to {most}"

    return check
