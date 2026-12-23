"""Strict typing consumer for the installed wheel."""

from rhapsode import RhapsodeError


def recovery(error: RhapsodeError) -> tuple[str, int, int] | tuple[int, int, int]:
    if error.code == "ERR_RHAPSODE_LIMIT_EXCEEDED":
        return error.resource, error.limit, error.required
    if error.code == "ERR_RHAPSODE_WRITER_AHEAD":
        return error.station, error.held, error.incoming
    raise error
