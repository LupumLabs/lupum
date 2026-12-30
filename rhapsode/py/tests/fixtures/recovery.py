"""Strict typing consumer for the installed wheel."""

from rhapsode import Concurrent, ElementId, Empty, ObservedMap, One, Read, RhapsodeError


def recovery(error: RhapsodeError) -> str | tuple[int, int, int]:
    if error.code == "LimitExceeded" and error.resource is not None:
        return error.resource
    if error.station is not None and error.held is not None and error.incoming is not None:
        return error.station, error.held, error.incoming
    raise error


def by_kind(read: Read) -> bytes | int:
    if read.kind == "one":
        return read.value
    return read.versions


def by_class(read: Read) -> bytes | None:
    return read.value if isinstance(read, One) else None


def by_match(read: Read) -> tuple[ElementId, bytes] | int:
    match read:
        case Empty():
            return 0
        case One(element, value):
            return element, value
        case Concurrent(versions):
            return versions


def titles(replica: ObservedMap, peer: ObservedMap) -> dict[bytes, bytes | None]:
    replica.set_limits(max_keys=10, max_versions=2)
    applied = replica.apply_batch([("remove", b"old"), ("put", b"title", b"draft")])
    changed: bool = peer.receive(applied.change)
    answer: bytes = replica.changes_since(peer.claim())
    if changed and b"title" in peer and len(peer) == 1:
        peer.receive(answer)
    held: dict[ElementId, bytes] = {v.element: v.value for v in peer.versions(b"title")}
    assert applied.events[-1] in held
    assert list(replica) == list(replica.keys())
    return {key: by_class(read) for key, read in replica.items()}


def mistakes(replica: ObservedMap, error: RhapsodeError) -> None:
    """Each one that the types let pass is an unused comment, and so an error."""
    replica[b"title"]  # type: ignore[index]
    replica.put(b"title")  # type: ignore[call-arg]
    replica.apply_batch([("insert", b"title")])  # type: ignore[list-item]
    replica.apply_batch([], 1_024)  # type: ignore[call-arg]
    replica.get(b"title").value.hex()  # type: ignore[union-attr]
    error.code == "Capacity"  # type: ignore[comparison-overlap]
