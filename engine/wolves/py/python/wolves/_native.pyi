"""Every type of the package. The modules re-export from here."""

from collections.abc import Awaitable, Callable, Coroutine, Iterable
from datetime import date
from types import GenericAlias
from typing import Any, ClassVar, Generic, Literal, NoReturn, TypeVar, final

_T = TypeVar("_T")
_T_co = TypeVar("_T_co", covariant=True)
_H_co = TypeVar("_H_co", covariant=True)
_L = TypeVar("_L", str, bytes)

class WolvesError(Exception):
    """A refusal. `code` is a stable name for its reason."""

    code: str

class InvalidInput(WolvesError, ValueError):
    """A constructor or decoder refused its input."""

class FlowDenied(WolvesError):
    """A clearance does not admit a label. `violations` lists every reason."""

    violations: tuple[FlowViolation, ...] | tuple[LineageFlowViolation, ...]

class Unsent(WolvesError):
    """A letter did not go, and the tool was not touched. `parcel` has it, with the lineage that was judged, and
    `policy` and `flow` list what was in the way. If `is_handed_back`, nothing was, and the delivery said
    `raise Unsent`. If not, it can have run all the same, and passed on what another `send` refused."""

    parcel: Parcel[Any]
    policy: tuple[PolicyViolation, ...]
    flow: tuple[LineageFlowViolation, ...]
    is_handed_back: bool

class LeaseConflict(WolvesError):
    """Another holder has a scope that overlaps: `held` by `holder` against `requested`."""

    holder: str
    held: str
    requested: str

class RelayRefused(WolvesError):
    """A claim was not admitted. `axes` lists where it exceeds its parent, if that is why."""

    axes: tuple[str, ...]

@final
class Capability:
    """Atomic authority over one kind of operation."""

    MODEL_ROUTE: ClassVar[Capability]
    TOOL_INVOKE: ClassVar[Capability]
    DATA_EGRESS: ClassVar[Capability]
    STORAGE_READ: ClassVar[Capability]
    STORAGE_WRITE: ClassVar[Capability]
    POLICY_MUTATE: ClassVar[Capability]
    AGENT_LOOP: ClassVar[Capability]
    DOMAIN_PLUGIN: ClassVar[Capability]
    def __new__(cls, value: str) -> Capability: ...
    @property
    def value(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Capability: ...
    def __deepcopy__(self, _memo: Any) -> Capability: ...

@final
class DataClassification:
    """Sensitivity of data, in order. Restricted data never leaves the trust boundary."""

    PUBLIC: ClassVar[DataClassification]
    INTERNAL: ClassVar[DataClassification]
    CONFIDENTIAL: ClassVar[DataClassification]
    RESTRICTED: ClassVar[DataClassification]
    def __new__(cls, value: str) -> DataClassification: ...
    @property
    def value(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __lt__(self, other: DataClassification, /) -> bool: ...
    def __le__(self, other: DataClassification, /) -> bool: ...
    def __gt__(self, other: DataClassification, /) -> bool: ...
    def __ge__(self, other: DataClassification, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> DataClassification: ...
    def __deepcopy__(self, _memo: Any) -> DataClassification: ...

@final
class ToolPolicy:
    """Which tools may be called, and how large their arguments may be."""

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(cls, no_constructor: NoReturn, /) -> ToolPolicy: ...
    @staticmethod
    def deny_all() -> ToolPolicy:
        """Permit no tool."""

    @staticmethod
    def allow_only(tools: Iterable[str], *, max_arg_bytes: int = 65536) -> ToolPolicy:
        """Permit these tools and no others. At most 256."""

    @staticmethod
    def deny_only(tools: Iterable[str], *, max_arg_bytes: int = 65536) -> ToolPolicy:
        """Permit every tool but these. At most 256."""

    @property
    def mode(self) -> Literal["deny_all", "allow_list", "deny_list"]: ...
    @property
    def tools(self) -> frozenset[str]: ...
    @property
    def max_arg_bytes(self) -> int: ...
    def is_tool_allowed(self, name: str) -> bool: ...
    def attenuate(self, other: ToolPolicy) -> ToolPolicy:
        """Permit what both permit.

        Two denylists are refused if they hold more than 256 tools together.
        """

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> ToolPolicy: ...
    def __deepcopy__(self, _memo: Any) -> ToolPolicy: ...

@final
class BudgetCeiling:
    """Ceilings on what an operation may spend. `None` is no ceiling."""

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(
        cls,
        *,
        max_cost_micro_usd: int | None = None,
        max_tokens: int | None = None,
        max_tool_calls: int | None = None,
    ) -> BudgetCeiling: ...
    @property
    def max_cost_micro_usd(self) -> int | None: ...
    @property
    def max_tokens(self) -> int | None: ...
    @property
    def max_tool_calls(self) -> int | None: ...
    def attenuate(self, other: BudgetCeiling) -> BudgetCeiling: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> BudgetCeiling: ...
    def __deepcopy__(self, _memo: Any) -> BudgetCeiling: ...

@final
class PolicyGrant:
    """What one principal may do.

    By default it has no capability and may call no tool. Without a ceiling for egress, `DATA_EGRESS`
    lets public data leave. Without a budget, spending has no limit.
    """

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(
        cls,
        principal: str,
        *,
        capabilities: Iterable[Capability] = (),
        max_egress_classification: DataClassification = ...,
        tool_policy: ToolPolicy = ...,
        budget: BudgetCeiling = ...,
    ) -> PolicyGrant: ...
    @staticmethod
    def from_json(json: str | bytes) -> PolicyGrant:
        """Decode a grant of at most 131072 bytes and 256 different tools.

        The bytes are counted before anything is read. Names are checked, and repeated tools
        dropped, after they are copied.
        """

    @property
    def principal(self) -> str: ...
    @property
    def capabilities(self) -> frozenset[Capability]: ...
    @property
    def max_egress_classification(self) -> DataClassification: ...
    @property
    def tool_policy(self) -> ToolPolicy: ...
    @property
    def budget(self) -> BudgetCeiling: ...
    def attenuate(self, narrower: PolicyGrant) -> PolicyGrant:
        """The most that both grants permit, for the principal of `narrower`.

        Two denylists are refused if they hold more than 256 tools together.
        """

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> PolicyGrant: ...
    def __deepcopy__(self, _memo: Any) -> PolicyGrant: ...

@final
class PolicyRequest:
    """One operation, as its caller describes it."""

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(
        cls,
        required_capabilities: Iterable[Capability],
        data_classification: DataClassification,
        is_external_egress: bool,
        *,
        sensitive_masking_active: bool = False,
        tool_name: str | None = None,
        tool_arg_bytes: int | None = None,
        estimated_cost_micro_usd: int | None = None,
        estimated_tokens: int | None = None,
        tool_call_count: int | None = None,
    ) -> PolicyRequest: ...
    @property
    def required_capabilities(self) -> frozenset[Capability]: ...
    @property
    def data_classification(self) -> DataClassification: ...
    @property
    def is_external_egress(self) -> bool: ...
    @property
    def sensitive_masking_active(self) -> bool: ...
    @property
    def tool_name(self) -> str | None: ...
    @property
    def tool_arg_bytes(self) -> int | None: ...
    @property
    def estimated_cost_micro_usd(self) -> int | None: ...
    @property
    def estimated_tokens(self) -> int | None: ...
    @property
    def tool_call_count(self) -> int | None: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> PolicyRequest: ...
    def __deepcopy__(self, _memo: Any) -> PolicyRequest: ...

@final
class PolicyViolation:
    """One reason why an operation is denied. It never holds untrusted text."""

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(cls, no_constructor: NoReturn, /) -> PolicyViolation: ...
    @property
    def kind(self) -> str: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> PolicyViolation: ...
    def __deepcopy__(self, _memo: Any) -> PolicyViolation: ...

@final
class PolicyDecision:
    """Answer to a request. Ask `is_allowed`, because the object itself is not a truth value."""

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(cls, no_constructor: NoReturn, /) -> PolicyDecision: ...
    @property
    def is_allowed(self) -> bool: ...
    @property
    def violations(self) -> tuple[PolicyViolation, ...]: ...
    def to_json(self) -> str: ...
    def __bool__(self) -> NoReturn: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> PolicyDecision: ...
    def __deepcopy__(self, _memo: Any) -> PolicyDecision: ...

def evaluate_policy(grant: PolicyGrant, request: PolicyRequest) -> PolicyDecision:
    """Decide whether `grant` permits `request`. Lists every violation, in a fixed order."""

@final
class Integrity:
    """Whether an adversary may have authored the content."""

    UNTRUSTED: ClassVar[Integrity]
    TRUSTED: ClassVar[Integrity]
    def __new__(cls, value: str) -> Integrity: ...
    @property
    def value(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Integrity: ...
    def __deepcopy__(self, _memo: Any) -> Integrity: ...

@final
class Reach:
    """Whether a sink is inside the trust boundary. An external one gets less data. This is no
    permission to send there, which is `Capability.DATA_EGRESS`."""

    LOCAL: ClassVar[Reach]
    EXTERNAL: ClassVar[Reach]
    def __new__(cls, value: str) -> Reach: ...
    @property
    def value(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Reach: ...
    def __deepcopy__(self, _memo: Any) -> Reach: ...

@final
class Spoor:
    """Label of what was read: how confidential, whether trusted, and from which sources."""

    PRISTINE: ClassVar[Spoor]
    TOP: ClassVar[Spoor]
    def __new__(
        cls,
        confidentiality: DataClassification,
        integrity: Integrity,
        sources: Iterable[int] = (),
    ) -> Spoor: ...
    @property
    def confidentiality(self) -> DataClassification: ...
    @property
    def integrity(self) -> Integrity: ...
    @property
    def sources(self) -> frozenset[int]: ...
    def join(self, other: Spoor) -> Spoor:
        """The least label above both."""

    def flows_to(self, other: Spoor) -> bool:
        """Whether `other` is at or above this label."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Spoor: ...
    def __deepcopy__(self, _memo: Any) -> Spoor: ...

@final
class Rise:
    """Label of a trail before and after it was raised."""

    def __new__(cls, no_constructor: NoReturn, /) -> Rise: ...
    @property
    def before(self) -> Spoor: ...
    @property
    def after(self) -> Spoor: ...
    @property
    def changed(self) -> bool: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Rise: ...
    def __deepcopy__(self, _memo: Any) -> Rise: ...

@final
class Trail:
    """Label of a session, which only rises. It has an identity and no copy."""

    def __new__(cls, floor: Spoor) -> Trail:
        """Start at `floor`."""

    @property
    def current(self) -> Spoor: ...
    def raise_(self, spoor: Spoor) -> Rise:
        """Join `spoor` to the label."""

    def raiser(self) -> Raiser:
        """Hand out the right to raise this trail, without the trail itself."""

@final
class Raiser:
    """Right to raise one trail."""

    def __new__(cls, no_constructor: NoReturn, /) -> Raiser: ...
    @property
    def current(self) -> Spoor: ...
    def raise_(self, spoor: Spoor) -> Rise:
        """Join `spoor` to the label of the trail."""

@final
class Clearance:
    """What a sink accepts."""

    STRICTEST: ClassVar[Clearance]
    def __new__(
        cls,
        max_confidentiality: DataClassification,
        min_integrity: Integrity,
        barred_sources: Iterable[int],
        reach: Reach,
    ) -> Clearance: ...
    @property
    def max_confidentiality(self) -> DataClassification: ...
    @property
    def min_integrity(self) -> Integrity: ...
    @property
    def barred_sources(self) -> frozenset[int]: ...
    @property
    def reach(self) -> Reach: ...
    @property
    def ceiling(self) -> Spoor:
        """The highest label that is admitted."""

    def attenuate(self, other: Clearance) -> Clearance:
        """The strictest of both on every bound."""

    def admit(self, spoor: Spoor) -> None:
        """Return if the sink accepts `spoor`, and raise `FlowDenied` if not."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Clearance: ...
    def __deepcopy__(self, _memo: Any) -> Clearance: ...

@final
class FlowViolation:
    """One bound of a clearance that a label exceeds."""

    def __new__(cls, no_constructor: NoReturn, /) -> FlowViolation: ...
    @property
    def kind(self) -> str: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> FlowViolation: ...
    def __deepcopy__(self, _memo: Any) -> FlowViolation: ...

@final
class Lineage:
    """What a value descends from: how confidential it is, whether to trust it, and its sources by name."""

    PRISTINE: ClassVar[Lineage]
    TOP: ClassVar[Lineage]
    def __new__(
        cls,
        confidentiality: DataClassification,
        integrity: Integrity,
        sources: Iterable[str] | None = (),
    ) -> Lineage:
        """At most 512 sources, repeats included, or `None` for every source."""

    @staticmethod
    def from_json(json: str | bytes) -> Lineage:
        """Decode at most 131072 bytes."""

    @property
    def confidentiality(self) -> DataClassification: ...
    @property
    def integrity(self) -> Integrity: ...
    @property
    def sources(self) -> tuple[str, ...] | None:
        """The names in order, or `None` for every source."""

    def join(self, other: Lineage) -> Lineage:
        """The least lineage above both. It has every source if the names of both are more than 512."""

    def flows_to(self, other: Lineage) -> bool:
        """Whether `other` is at or above this lineage."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Lineage: ...
    def __deepcopy__(self, _memo: Any) -> Lineage: ...

# `wolves.lineage` has this one, and two more below, by the name without `Lineage`, which is also what they call
# themselves. The names of the crate root are the same, and here each class needs one of its own.
@final
class LineageClearance:
    """What a sink accepts, with the sources that it bars by name. `wolves.Clearance` is the one by number."""

    STRICTEST: ClassVar[LineageClearance]
    def __new__(
        cls,
        max_confidentiality: DataClassification,
        min_integrity: Integrity,
        barred_sources: Iterable[str] | None,
        reach: Reach,
    ) -> LineageClearance:
        """At most 512 barred sources, repeats included, or `None` to bar every source."""

    @staticmethod
    def from_json(json: str | bytes) -> LineageClearance:
        """Decode at most 131072 bytes."""

    @property
    def max_confidentiality(self) -> DataClassification: ...
    @property
    def min_integrity(self) -> Integrity: ...
    @property
    def barred_sources(self) -> tuple[str, ...] | None:
        """The names in order, or `None` for every source."""

    @property
    def reach(self) -> Reach: ...
    def attenuate(self, other: LineageClearance) -> LineageClearance:
        """The strictest of both on every bound. It bars every source if both bar more than 512."""

    def admit(self, lineage: Lineage) -> None:
        """Return if the sink accepts `lineage`, and raise `FlowDenied` if not."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> LineageClearance: ...
    def __deepcopy__(self, _memo: Any) -> LineageClearance: ...

@final
class LineageFlowViolation:
    """One bound of a clearance that a lineage exceeds. `to_json` names the barred sources that the lineage
    has. `str` and `repr` only count them, because a peer may have chosen the names."""

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(cls, no_constructor: NoReturn, /) -> LineageFlowViolation: ...
    @property
    def kind(self) -> str: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> LineageFlowViolation: ...
    def __deepcopy__(self, _memo: Any) -> LineageFlowViolation: ...

@final
class LineageTrail:
    """Lineage of a session, which only rises. It has an identity and no copy. `wolves.Trail` is the one by number."""

    def __new__(cls, floor: Lineage) -> LineageTrail:
        """Start at `floor`."""

    @property
    def current(self) -> Lineage: ...
    def raise_(self, lineage: Lineage) -> Lineage | None:
        """Join `lineage` to the lineage of the trail. Return the one from before, or `None` if nothing changed."""

@final
class Parcel(Generic[_T_co]):
    """A value, and its lineage, which is what it descends from. `open` gives the value, and raises a trail to the
    lineage first. Apart from that, only the work of `map` and a delivery get to see it. Nothing here compares
    the value or copies it. It is the very object that was given, so put in what nobody changes. It is not a
    secret: whoever can read the memory can read it."""

    def __new__(cls, lineage: Lineage, value: _T_co) -> Parcel[_T_co]:
        """Keep `value` together with its `lineage`. This is for a value that comes from elsewhere, and the host
        says what it descends from. What an agent hands to another has the lineage of its trail, which is
        `trail.current`."""

    @property
    def lineage(self) -> Lineage:
        """The lineage, which anybody may see."""

    def open(self, trail: LineageTrail) -> _T_co:
        """Raise `trail` to the lineage, and return the value. If the work of `map` or a delivery failed there is
        none, and this raises a `WolvesError` with the code `work_failed`.

        `trail` is that of whoever gets to see the value. A new one would forget what they had read before."""

    def map(self, f: Callable[[_T_co], _T]) -> Parcel[_T]:
        """Call `f` on the value, and give the result the same lineage. If `f` raises an `Exception`, that
        is dropped, because it may quote the value. The result is then a parcel without a value, which the
        next `map` passes on without a call. Any other exception, such as a `KeyboardInterrupt`, goes through.

        To keep the reason in the parcel, let `f` return a code or a text that it makes from the value alone.
        Never return the exception itself: it refers to its frames, and to whatever the caller was handling,
        of which this lineage knows nothing.

        `f` gets the value itself, and nothing sees whether it keeps or shows it. So give only work that does
        neither. Nor does the lineage know what else `f` puts into the result. If that has a lineage too, `zip`
        the two first."""

    def raised(self, by: Lineage) -> Parcel[_T_co]:
        """Join `by` into the lineage."""

    def zip(self, other: Parcel[_T]) -> Parcel[tuple[_T_co, _T]]:
        """Put two values into one tuple, with the join of their lineages. If one of them is missing, so is
        the tuple."""

    def __class_getitem__(cls, item: Any, /) -> GenericAlias:
        """For annotations, such as `Parcel[str]`."""

@final
class Means(Generic[_H_co]):
    """The means to use a tool: what it accepts, what it adds to an answer, and how to reach it. They are the
    same for every agent. Nothing here returns the handle, and only a delivery gets it. It is not a secret:
    whoever digs finds it."""

    def __new__(
        cls,
        name: str,
        accepts: LineageClearance,
        emits: Lineage,
        handle: _H_co,
        *,
        requires: Iterable[Capability] = (),
    ) -> Means[_H_co]:
        """Describe the tool `name`.

        `accepts` also says whether what is sent leaves the trust boundary. `emits` is the lineage of what the
        tool itself brings into an answer, such as that of a web page. A tool that remembers what one agent
        sent, and tells it to another, has to have that in `emits`, because nothing else knows of it.

        `requires` lists what an agent needs besides `TOOL_INVOKE`, such as `STORAGE_WRITE`. What leaves the
        trust boundary needs `DATA_EGRESS` anyway. With `MODEL_ROUTE`, a grant that has a ceiling for cost or
        tokens closes the way, because nothing here gives an estimate."""

    @property
    def name(self) -> str: ...
    @property
    def accepts(self) -> LineageClearance: ...
    @property
    def emits(self) -> Lineage: ...
    def affords(self, grant: PolicyGrant, trail: LineageTrail, call: int) -> Affordance[_H_co]:
        """Say what this tool offers an agent with `grant` that has read `trail`, in its `call`th call, from 1.

        This believes what the host says: nothing notices the trail of another agent, or a wrong count. It looks
        at the trail anew when it sends, but keeps this `grant` and this `call`. So after either has changed, ask
        again."""

    def __class_getitem__(cls, item: Any, /) -> GenericAlias:
        """For annotations, such as `Means[Client]`."""

@final
class Affordance(Generic[_H_co]):
    """What a tool offers one agent, from where that agent now stands. Whoever asks gets an answer for the trail
    as it is then, so none goes stale. It is for one act, because it holds the number of the call."""

    def __new__(cls, no_constructor: NoReturn, /) -> Affordance[_H_co]: ...
    @property
    def is_open(self) -> bool:
        """Whether anything at all could be sent. What is closed stays closed, whatever else the agent reads.

        It is about the tool and the agent, so it says the same after this was used."""

    @property
    def policy(self) -> tuple[PolicyViolation, ...]:
        """What the policy has against it."""

    @property
    def flow(self) -> tuple[LineageFlowViolation, ...]:
        """What the clearance of the tool has against it."""

    def send(self, letter: _L | Parcel[_L], deliver: Callable[[_H_co, _L], _T]) -> Parcel[_T]:
        """Send `letter`, an exact `str` or `bytes`, and return the answer in a parcel. If the letter does not
        go, this raises `Unsent`.

        What this agent says goes as it is, and has the lineage of its trail. What comes from elsewhere, such as
        a page that it has not read, goes in its `Parcel`.

        This judges anew, with the size of the letter in UTF-8, and with its lineage joined with that of the
        trail. A text of more than 1,048,576 characters is too long for every policy, so it is not encoded,
        and counts as one byte more than that. The answer descends from both, and from what the tool adds.
        Nobody asks here what the call costs, so a host with a ceiling for cost or tokens still asks about
        those itself.

        `deliver` gets the handle and the letter itself, without its lineage, and no trail rises. So it is the
        end of the way, and what it gives to the tool has to be this letter and no more.

        What it returns is the answer. The handle must not get out by that, nor a copy of it: whoever has it
        can reach the tool without being asked anything. If `deliver` raises an `Exception`, that is dropped,
        as in `Parcel.map`. The tool may have been touched, so this too is an answer, and has no value. To hand
        the letter back before it has touched anything, `deliver` says `raise Unsent`. If it returns an
        awaitable, that is a `TypeError`, by which time it has run. A generator of `types.coroutine` passes for
        an answer.

        Any other exception goes through, such as a cancellation. The frames in its traceback have the bare
        letter, so do not log their variables.

        The lineage of the answer knows of the letter, the trail, and the tool. So `deliver` goes by nothing else,
        neither in what it returns nor in whether it hands the letter back. If it needs more, such as what is in
        another parcel, send the letter in a parcel that has the lineage of that, too. Python cannot check this, and an
        answer can come out with too low a lineage.

        How this ends is something read, too. It descends from the letter that was sent, since it depends on how
        long that is and on what the delivery makes of it. If the delivery passed on the `Unsent` of
        another `send`, it also descends from what that one judged, which is in `unsent.parcel.lineage`. And if a
        delivery decided by what only its tool knows, such as whether it is busy, it also descends from the
        `emits` of that tool, which is in no lineage of an `Unsent`. Whatever a host does because of it has these
        lineages:

        * Before it tells the agent of an `Unsent`, it raises the trail of that agent by
          `unsent.parcel.lineage`, and before it tells of an answer, by the lineage of the parcel that was sent, if
          there was one. In both cases it also raises it by `emits`, if a delivery decided so.
        * Before it sends the letter to another tool instead, it raises `unsent.parcel` by that `emits`. To
          try the same tool again needs nothing, since that knows already.

        If `unsent.is_handed_back` is false, `deliver` can have run all the same, and passed on what another
        `send` refused."""

    def send_async(
        self, letter: _L | Parcel[_L], deliver: Callable[[_H_co, _L], Awaitable[_T]]
    ) -> Coroutine[Any, Any, Parcel[_T]]:
        """As `send`, for a `deliver` that returns an awaitable. This returns a coroutine, to be awaited once.

        Until then nothing happens, and this can still be used. The first step of the `await` looks at the
        trail, judges, calls `deliver`, and starts what that returned. After it the agent can read on, which
        does not change the lineage of the answer. How this ends is something read, as with `send`.

        A delivery can wait before it touches the tool. So from the first step on, the host drives the call
        whatever the agent reads: whether it goes on or is cancelled must not depend on what the agent has
        read since, or the tool could tell what that was. To cancel a call that is under way tells the tool
        so, and whoever does that does not know how it ended. An `Exception` that `deliver` raises then is
        dropped as well.

        Await or close each call before you let go of it, and let no delivery wait for anything while it is
        closed. Or else Python ends the call on its own. What it then reports by itself, to
        `sys.unraisablehook`, does not pass through here and can have the letter."""

    def __class_getitem__(cls, item: Any, /) -> GenericAlias:
        """For annotations, such as `Affordance[Client]`."""

@final
class SourceRegistry:
    """The sources that one host knows, each with a number that means something only within its registry.
    It has an identity and no copy."""

    def __new__(cls, names: Iterable[str] = ()) -> SourceRegistry:
        """At most 127 names, repeats included. They are numbered in sorted order."""

    def learn(self, names: Iterable[str]) -> bool:
        """Give the next numbers to those of `names` that have none, for a lineage from elsewhere. `resolve`
        is then exact for them, and `describe` can say them again. No number changes.

        At most 512 names, repeats included. Return `False` and change nothing if the registry would
        have more than 127. That needs no handling, because a lineage with a name that is not registered
        rises.
        """

    @property
    def names(self) -> tuple[str, ...]:
        """The names in the order of their numbers."""

    def id(self, name: str) -> int | None:
        """The number of the source called `name`, or `None` if it is not registered."""

    def name(self, id: int) -> str | None:
        """The name of the source numbered `id`, or `None` if it has none."""

    def select(self, names: Iterable[str]) -> frozenset[int]:
        """The numbers of `names`, for a `wolves.Clearance` or a `Spoor`. A name that is not registered is
        refused."""

    def names_of(self, sources: Iterable[int]) -> tuple[str, ...] | None:
        """The names of `sources` in order, or `None`, which stands for every source, if one has none."""

    def describe(self, spoor: Spoor) -> Lineage:
        """Name the sources of `spoor`. A number without a name becomes every source."""

    def resolve(self, lineage: Lineage) -> Spoor:
        """Number the sources of `lineage`, to raise a trail with. Names that are not registered become
        all the numbers without a name, of which there is always one."""

@final
class ScopeSet:
    """Set of scopes. It holds none that another one covers. "/" is everything."""

    def __new__(cls, scopes: Iterable[str] = ()) -> ScopeSet:
        """At most 64 scopes."""

    @staticmethod
    def from_json(json: str | bytes) -> ScopeSet:
        """Decode at most 2097152 bytes."""

    @property
    def scopes(self) -> tuple[str, ...]: ...
    def covers(self, path: str) -> bool:
        """Whether one of the scopes covers `path`. Letter case counts."""

    def overlaps(self, other: ScopeSet) -> bool:
        """Whether writers in the two sets could collide. The case of ASCII letters is ignored."""

    def attenuate(self, other: ScopeSet) -> ScopeSet:
        """The set that covers what both cover."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> ScopeSet: ...
    def __deepcopy__(self, _memo: Any) -> ScopeSet: ...

@final
class WriteLease:
    """Right of one holder to write in some scopes."""

    def __new__(cls, holder: str, scopes: ScopeSet) -> WriteLease: ...
    @staticmethod
    def from_json(json: str | bytes) -> WriteLease:
        """Decode at most 2097152 bytes."""

    @property
    def holder(self) -> str: ...
    @property
    def scopes(self) -> ScopeSet: ...
    def covers(self, path: str) -> bool:
        """Whether one of the scopes covers `path`. Letter case counts. Whether the lease is in force,
        is for `LeaseTable.permits`."""

    def overlaps(self, other: WriteLease) -> bool:
        """Whether writers under the two leases could collide, whoever holds them. The case of ASCII
        letters is ignored."""

    def attenuate(self, narrower: WriteLease) -> WriteLease:
        """What both leases permit, for the holder of `narrower`."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> WriteLease: ...
    def __deepcopy__(self, _memo: Any) -> WriteLease: ...

@final
class LeaseTable:
    """Leases in force, of which no two holders overlap. It has an identity and no copy."""

    def __new__(cls) -> LeaseTable: ...
    @staticmethod
    def from_json(json: str | bytes) -> LeaseTable:
        """Decode at most 17825792 bytes, which is more than a full table has. Leases that could not
        all be granted are refused."""

    def grant(self, lease: WriteLease) -> WriteLease | None:
        """Put `lease` in place of what its holder had, and return that.

        If it overlaps the lease of another holder, raise `LeaseConflict` and change nothing. If it
        overlaps none, a table of 256 holders still refuses another with a `WolvesError`, whose code is
        `table_full`.
        """

    def release(self, holder: str) -> WriteLease | None:
        """Remove and return the lease of `holder`."""

    def permits(self, principal: str, path: str) -> bool:
        """Whether `principal` holds a lease that covers `path`."""

    @property
    def leases(self) -> tuple[WriteLease, ...]:
        """The leases, by holder."""

    def to_json(self) -> str: ...

@final
class GangEpoch:
    """One life of the gang, such as `E1`. An engine that starts over may count from 1 again, and this keeps
    what it counts then apart from what it counted before. A later one is greater."""

    def __new__(cls, name: str) -> GangEpoch: ...
    @property
    def number(self) -> int: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __lt__(self, other: GangEpoch, /) -> bool: ...
    def __le__(self, other: GangEpoch, /) -> bool: ...
    def __gt__(self, other: GangEpoch, /) -> bool: ...
    def __ge__(self, other: GangEpoch, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> GangEpoch: ...
    def __deepcopy__(self, _memo: Any) -> GangEpoch: ...

@final
class AgentId:
    """Name of an agent: 1 to 128 bytes of `[a-z0-9._-]`, of which the first is a letter or a digit. Its `str`
    is the principal of the agent's `PolicyGrant`."""

    def __new__(cls, name: str) -> AgentId: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __lt__(self, other: AgentId, /) -> bool: ...
    def __le__(self, other: AgentId, /) -> bool: ...
    def __gt__(self, other: AgentId, /) -> bool: ...
    def __ge__(self, other: AgentId, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> AgentId: ...
    def __deepcopy__(self, _memo: Any) -> AgentId: ...

@final
class TaskId:
    """A task, such as `E1:T1`."""

    def __new__(cls, name: str) -> TaskId: ...
    @property
    def epoch(self) -> GangEpoch:
        """The life of the gang that it belongs to."""

    @property
    def number(self) -> int: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __lt__(self, other: TaskId, /) -> bool: ...
    def __le__(self, other: TaskId, /) -> bool: ...
    def __gt__(self, other: TaskId, /) -> bool: ...
    def __ge__(self, other: TaskId, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> TaskId: ...
    def __deepcopy__(self, _memo: Any) -> TaskId: ...

@final
class Barrier:
    """What shuts a place where a write may be half done, such as `E1:B1`. It is a name and no proof."""

    def __new__(cls, name: str) -> Barrier: ...
    @property
    def epoch(self) -> GangEpoch:
        """The life of the gang that it belongs to."""

    @property
    def number(self) -> int: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __lt__(self, other: Barrier, /) -> bool: ...
    def __le__(self, other: Barrier, /) -> bool: ...
    def __gt__(self, other: Barrier, /) -> bool: ...
    def __ge__(self, other: Barrier, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Barrier: ...
    def __deepcopy__(self, _memo: Any) -> Barrier: ...

@final
class Incarnation:
    """One start of one agent, such as `E1:ada:g1`. A worker that was cut off may still be at work while another
    runs under the same name, and this tells the two apart. It is a name and no proof."""

    def __new__(cls, name: str) -> Incarnation: ...
    @property
    def epoch(self) -> GangEpoch:
        """The life of the gang that the start belongs to."""

    @property
    def agent(self) -> AgentId:
        """Whose start it is."""

    @property
    def generation(self) -> int:
        """Its number. A later start of the agent has a higher one, and there may be none with a number in
        between."""

    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __lt__(self, other: Incarnation, /) -> bool: ...
    def __le__(self, other: Incarnation, /) -> bool: ...
    def __gt__(self, other: Incarnation, /) -> bool: ...
    def __ge__(self, other: Incarnation, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Incarnation: ...
    def __deepcopy__(self, _memo: Any) -> Incarnation: ...

@final
class Revision:
    """A point in the history of the gang, such as `E1:42`. It also stands for the state that a file was in
    then."""

    def __new__(cls, name: str) -> Revision: ...
    @property
    def epoch(self) -> GangEpoch:
        """The life of the gang that the history belongs to."""

    @property
    def count(self) -> int:
        """How many entries there are up to here. 0 is before the first."""

    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __lt__(self, other: Revision, /) -> bool: ...
    def __le__(self, other: Revision, /) -> bool: ...
    def __gt__(self, other: Revision, /) -> bool: ...
    def __ge__(self, other: Revision, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Revision: ...
    def __deepcopy__(self, _memo: Any) -> Revision: ...

@final
class TaskTitle:
    """What a task is called: one line of at most 256 bytes. Something in it shows, and nothing hides. `str` and
    `repr` say only how long it is."""

    def __new__(cls, text: str) -> TaskTitle: ...
    @property
    def text(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> TaskTitle: ...
    def __deepcopy__(self, _memo: Any) -> TaskTitle: ...

@final
class Prompt:
    """What is said to an agent, in at most 4096 bytes. Something in it shows. `str` and `repr` say only how long
    it is."""

    def __new__(cls, text: str) -> Prompt: ...
    @property
    def text(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Prompt: ...
    def __deepcopy__(self, _memo: Any) -> Prompt: ...

@final
class Answer:
    """What an agent said in return, in at most 131072 bytes, possibly nothing. `str` and `repr` say only how
    long it is."""

    def __new__(cls, text: str) -> Answer: ...
    @property
    def text(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Answer: ...
    def __deepcopy__(self, _memo: Any) -> Answer: ...

@final
class Contents:
    """All that a file is to have in it, possibly nothing: at most 1048576 bytes of UTF-8. `str` and `repr` say
    only how many. A later version may take any bytes, so this gives `bytes` also for a `str`."""

    def __new__(cls, data: str | bytes) -> Contents: ...
    @property
    def data(self) -> bytes: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Contents: ...
    def __deepcopy__(self, _memo: Any) -> Contents: ...

@final
class TaskEnd:
    """How a task ended: what it asked for is there, or is not there although it was tried, or nobody wants it
    any more. There may be more ways in a later version."""

    COMPLETED: ClassVar[TaskEnd]
    FAILED: ClassVar[TaskEnd]
    CANCELLED: ClassVar[TaskEnd]
    def __new__(cls, value: str) -> TaskEnd: ...
    @property
    def value(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> TaskEnd: ...
    def __deepcopy__(self, _memo: Any) -> TaskEnd: ...

@final
class Silence:
    """Why there is no answer: the prompt was refused before it left, or no answer came, or one that could not
    be read or was too long, or one that came too late. There may be more reasons in a later version."""

    NOT_SENT: ClassVar[Silence]
    FAILED: ClassVar[Silence]
    UNUSABLE: ClassVar[Silence]
    LATE: ClassVar[Silence]
    def __new__(cls, value: str) -> Silence: ...
    @property
    def value(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Silence: ...
    def __deepcopy__(self, _memo: Any) -> Silence: ...

@final
class DateWindow:
    """Days from `first` to `last`, both included."""

    def __new__(cls, first: date, last: date) -> DateWindow: ...
    @staticmethod
    def from_json(json: str | bytes) -> DateWindow:
        """Decode at most 2097152 bytes."""

    @property
    def first(self) -> date: ...
    @property
    def last(self) -> date: ...
    def contains(self, day: date) -> bool: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> DateWindow: ...
    def __deepcopy__(self, _memo: Any) -> DateWindow: ...

@final
class Severity:
    """How serious a finding is, in order."""

    LOW: ClassVar[Severity]
    MEDIUM: ClassVar[Severity]
    HIGH: ClassVar[Severity]
    CRITICAL: ClassVar[Severity]
    def __new__(cls, value: str) -> Severity: ...
    @property
    def value(self) -> str: ...
    @property
    def priority(self) -> str:
        """Its name in review vocabulary: `P0`, `P1`, `P2`, or `note`."""

    @staticmethod
    def from_priority(name: str) -> Severity:
        """The level that `priority` names exactly so."""

    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __lt__(self, other: Severity, /) -> bool: ...
    def __le__(self, other: Severity, /) -> bool: ...
    def __gt__(self, other: Severity, /) -> bool: ...
    def __ge__(self, other: Severity, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Severity: ...
    def __deepcopy__(self, _memo: Any) -> Severity: ...

@final
class Outcome:
    """What a verdict comes to. Compare it, because the object itself is not a truth value."""

    PASS: ClassVar[Outcome]
    PASS_WITH_WAIVERS: ClassVar[Outcome]
    BLOCK: ClassVar[Outcome]
    def __new__(cls, value: str) -> Outcome: ...
    @property
    def value(self) -> str: ...
    def __bool__(self) -> NoReturn: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Outcome: ...
    def __deepcopy__(self, _memo: Any) -> Outcome: ...

@final
class Finding:
    """One violation of a rule, with or without a place."""

    def __new__(
        cls, rule: str, severity: Severity, *, path: str | None = None, line: int | None = None
    ) -> Finding: ...
    @staticmethod
    def from_json(json: str | bytes) -> Finding:
        """Decode at most 2097152 bytes."""

    @property
    def rule(self) -> str: ...
    @property
    def severity(self) -> Severity: ...
    @property
    def path(self) -> str | None: ...
    @property
    def line(self) -> int | None: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Finding: ...
    def __deepcopy__(self, _memo: Any) -> Finding: ...

@final
class Assessment:
    """Findings, and whether whoever looked for them got to the end."""

    def __new__(cls, findings: Iterable[Finding], *, complete: bool) -> Assessment:
        """At most 1024 findings, repeats included."""

    @staticmethod
    def from_json(json: str | bytes) -> Assessment:
        """Decode at most 2097152 bytes."""

    @property
    def complete(self) -> bool: ...
    @property
    def findings(self) -> tuple[Finding, ...]:
        """The findings, the most severe first."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Assessment: ...
    def __deepcopy__(self, _memo: Any) -> Assessment: ...

@final
class Waiver:
    """Accepted exception to one rule in one scope, for a window of days."""

    def __new__(
        cls,
        rule: str,
        *,
        scope: str,
        max_severity: Severity,
        window: DateWindow,
        approver: str,
    ) -> Waiver: ...
    @staticmethod
    def from_json(json: str | bytes) -> Waiver:
        """Decode at most 2097152 bytes."""

    @property
    def rule(self) -> str: ...
    @property
    def scope(self) -> str: ...
    @property
    def max_severity(self) -> Severity: ...
    @property
    def window(self) -> DateWindow: ...
    @property
    def approver(self) -> str: ...
    def covers(self, finding: Finding, today: date) -> bool:
        """Whether this is a waiver of `finding` on the day `today`."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Waiver: ...
    def __deepcopy__(self, _memo: Any) -> Waiver: ...

@final
class GatePolicy:
    """What a gate lets through. By default, no finding."""

    def __new__(
        cls,
        *,
        tolerated: Severity | None = None,
        waivable: Severity | None = None,
        waivers: Iterable[Waiver] = (),
    ) -> GatePolicy:
        """At most 256 waivers, repeats included."""

    @staticmethod
    def from_json(json: str | bytes) -> GatePolicy:
        """Decode at most 2097152 bytes."""

    @property
    def tolerated(self) -> Severity | None:
        """The highest severity that passes without a waiver."""

    @property
    def waivable(self) -> Severity | None:
        """The highest severity that a waiver can excuse."""

    @property
    def waivers(self) -> tuple[Waiver, ...]: ...
    def evaluate(self, assessment: Assessment, today: date) -> Verdict:
        """Judge `assessment` on the day `today`, which the caller supplies."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> GatePolicy: ...
    def __deepcopy__(self, _memo: Any) -> GatePolicy: ...

@final
class Verdict:
    """Judgment of a gate. Ask `passes`, because the object itself is not a truth value."""

    def __new__(cls, no_constructor: NoReturn, /) -> Verdict: ...
    @property
    def outcome(self) -> Outcome: ...
    @property
    def passes(self) -> bool:
        """Whether the assessment is complete and nothing blocks."""

    @property
    def complete(self) -> bool: ...
    @property
    def blocking(self) -> tuple[Finding, ...]: ...
    @property
    def waived(self) -> int:
        """How many findings pass only because they are waived."""

    def __bool__(self) -> NoReturn: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> Verdict: ...
    def __deepcopy__(self, _memo: Any) -> Verdict: ...

@final
class Bounds:
    """Everything that limits one principal, who is the principal of the grant."""

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(
        cls,
        grant: PolicyGrant,
        *,
        writes: ScopeSet,
        clearance: LineageClearance,
        floor: Lineage,
    ) -> Bounds:
        """The clearance bars at most 127 sources by name. A floor that names more than that is one of every
        source."""

    @property
    def principal(self) -> str: ...
    @property
    def grant(self) -> PolicyGrant: ...
    @property
    def writes(self) -> ScopeSet:
        """Where the principal may write."""

    @property
    def clearance(self) -> LineageClearance:
        """The clearance of the principal's sinks."""

    @property
    def floor(self) -> Lineage:
        """The lineage that the principal's trail starts from."""

    def write_lease(self) -> WriteLease:
        """The principal's write scopes, for a `LeaseTable`."""

    def attenuate(self, narrower: Bounds) -> Bounds:
        """The meet on every axis, for the principal of `narrower`. If both together name more than 127 sources in
        the floor, or bar more, that is every source."""

    def excess_over(self, outer: Bounds) -> tuple[str, ...]:
        """The axes on which this is not within `outer`."""

    def is_within(self, outer: Bounds) -> bool:
        """Whether this is within `outer` on every axis, whoever the principals are."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> Bounds: ...
    def __deepcopy__(self, _memo: Any) -> Bounds: ...

@final
class Relay:
    """Bounds that an issuer passed to a principal."""

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(cls, no_constructor: NoReturn, /) -> Relay: ...
    @staticmethod
    def root(bounds: Bounds) -> Relay:
        """Start a chain from bounds that the caller itself trusts."""

    def delegate(self, trail: LineageTrail, request: Bounds) -> Relay:
        """Pass the meet of these bounds and `request` to the principal of `request`. `trail` is the
        live one of the delegator's session, and what that has read joins the floor."""

    @property
    def issuer(self) -> str: ...
    @property
    def bounds(self) -> Bounds: ...
    def start_trail(self) -> LineageTrail:
        """Start the principal's trail at the floor. Keep it for the whole session, because each call
        starts another one, which knows nothing of what was read since."""

    def to_json(self) -> str:
        """What to send to the process of the principal, which reads it by `RelayClaim.from_json`."""

    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> Relay: ...
    def __deepcopy__(self, _memo: Any) -> Relay: ...

@final
class RelayClaim:
    """Relay as a peer states it. It carries no authority until a parent admits it. Who the peer is,
    is for the caller to authenticate."""

    def __new__(cls, no_constructor: NoReturn, /) -> RelayClaim: ...
    @staticmethod
    def from_json(json: str | bytes) -> RelayClaim:
        """Decode a claim of at most 131072 bytes."""

    @property
    def issuer(self) -> str:
        """Who claims to have issued the relay, which tells which parent to use."""

    @property
    def principal(self) -> str: ...
    def to_json(self) -> str: ...
    def admit(self, parent: Relay, trail: LineageTrail) -> Relay:
        """Turn the claim into a `Relay` if `parent` could have delegated it, and raise
        `RelayRefused` if not. `trail` is the live one of the parent's principal, and joins the
        floor."""

@final
class LicenseClass:
    """What a license asks of the packages that build on it."""

    PERMISSIVE: ClassVar[LicenseClass]
    WEAK_COPYLEFT: ClassVar[LicenseClass]
    STRONG_COPYLEFT: ClassVar[LicenseClass]
    NETWORK_COPYLEFT: ClassVar[LicenseClass]
    PROPRIETARY: ClassVar[LicenseClass]
    UNKNOWN: ClassVar[LicenseClass]
    def __new__(cls, value: str) -> LicenseClass: ...
    @property
    def value(self) -> str: ...
    def may_depend_on(self, dependency: LicenseClass) -> bool:
        """Whether a package of this class may depend on one of class `dependency`."""

    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> LicenseClass: ...
    def __deepcopy__(self, _memo: Any) -> LicenseClass: ...

@final
class PackageEntry:
    """One package, its license, and what it depends on."""

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(
        cls, name: str, license: LicenseClass, dependencies: Iterable[str] = ()
    ) -> PackageEntry:
        """At most 512 dependencies, repeats included."""

    @staticmethod
    def from_json(json: str | bytes) -> PackageEntry:
        """Decode at most 2097152 bytes."""

    @property
    def name(self) -> str: ...
    @property
    def license(self) -> LicenseClass: ...
    @property
    def dependencies(self) -> tuple[str, ...]: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> PackageEntry: ...
    def __deepcopy__(self, _memo: Any) -> PackageEntry: ...

@final
class OwnershipEntry:
    """Statement that a package owns a domain."""

    def __new__(cls, domain: str, owner: str) -> OwnershipEntry: ...
    @staticmethod
    def from_json(json: str | bytes) -> OwnershipEntry:
        """Decode at most 2097152 bytes."""

    @property
    def domain(self) -> str: ...
    @property
    def owner(self) -> str: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> OwnershipEntry: ...
    def __deepcopy__(self, _memo: Any) -> OwnershipEntry: ...

@final
class ExceptionEntry:
    """Decision of an approver to accept one subject for a window of days."""

    def __new__(cls, no_constructor: NoReturn, /) -> ExceptionEntry: ...
    @staticmethod
    def license(
        dependent: str, dependency: str, *, window: DateWindow, approver: str
    ) -> ExceptionEntry:
        """Accept one dependency whose license the table refuses."""

    @staticmethod
    def ownership(domain: str, owner: str, *, window: DateWindow, approver: str) -> ExceptionEntry:
        """Accept one owner of a domain beyond the first."""

    @staticmethod
    def from_json(json: str | bytes) -> ExceptionEntry:
        """Decode at most 2097152 bytes."""

    @property
    def kind(self) -> Literal["license", "ownership"]: ...
    @property
    def subject(self) -> tuple[str, str]:
        """The two names it was made with."""

    @property
    def window(self) -> DateWindow: ...
    @property
    def approver(self) -> str: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> ExceptionEntry: ...
    def __deepcopy__(self, _memo: Any) -> ExceptionEntry: ...

@final
class StackLedger:
    """Packages, owners, and exceptions as the caller declares them."""

    __hash__: ClassVar[None]  # type: ignore[assignment]
    def __new__(
        cls,
        packages: Iterable[PackageEntry],
        *,
        ownership: Iterable[OwnershipEntry] = (),
        exceptions: Iterable[ExceptionEntry] = (),
    ) -> StackLedger:
        """At most 512 packages, 512 ownership entries, and 256 exceptions, repeats included, with
        at most 8192 dependencies in all."""

    @staticmethod
    def from_json(json: str | bytes) -> StackLedger:
        """Decode at most 2097152 bytes."""

    @property
    def packages(self) -> tuple[PackageEntry, ...]:
        """The packages, by name."""

    @property
    def ownership(self) -> tuple[OwnershipEntry, ...]:
        """The ownership entries, by domain and then owner."""

    @property
    def exceptions(self) -> tuple[ExceptionEntry, ...]: ...
    def audit(self, today: date) -> tuple[StackFinding, ...]:
        """List every broken invariant on the day `today`, the most severe first."""

    def assess(self, today: date) -> Assessment:
        """State the audit as an `Assessment`, for a gate. If there are more than 1024 findings, it
        keeps the first of them and is incomplete, so no gate passes it."""

    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __copy__(self) -> StackLedger: ...
    def __deepcopy__(self, _memo: Any) -> StackLedger: ...

@final
class StackFinding:
    """Broken invariant of a ledger."""

    def __new__(cls, no_constructor: NoReturn, /) -> StackFinding: ...
    @property
    def kind(self) -> str: ...
    @property
    def rule(self) -> str: ...
    @property
    def severity(self) -> Severity: ...
    def to_finding(self) -> Finding: ...
    def to_json(self) -> str: ...
    def __eq__(self, other: object, /) -> bool: ...
    def __ne__(self, other: object, /) -> bool: ...
    def __hash__(self) -> int: ...
    def __copy__(self) -> StackFinding: ...
    def __deepcopy__(self, _memo: Any) -> StackFinding: ...

def render_brief(ledger: StackLedger, today: date) -> str:
    """Summarize `ledger` on the day `today` in at most 4096 bytes of ASCII, the most urgent first."""
