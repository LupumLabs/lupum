//! Classes over `wolves::affordance`.

use std::{
    ffi::CStr,
    mem,
    num::NonZeroU32,
    sync::atomic::{AtomicBool, Ordering},
};

use pyo3::{
    PyTraverseError, PyVisit, create_exception,
    exceptions::{PyBaseException, PyException, PyRuntimeError, PyTypeError},
    intern,
    prelude::*,
    sync::PyOnceLock,
    types::{PyBytes, PyCode, PyCodeMethods, PyDict, PyString, PyTuple, PyType, code::PyCodeInput},
};
use wolves::{
    CapabilitySet, MAX_TOOL_ARG_BYTES, affordance as kernel,
    lineage::{self, FlowDenial},
};

use crate::{
    capability::{PolicyGrant, ToolName},
    convert::{Arg, Argument, Checked, not_unicode, tuple},
    decision::PolicyViolation,
    error::{WolvesError, coded, refused},
    lineage::{Clearance, FlowViolation, Lineage, Parcel, Trail},
    release::release,
};

create_exception!(
    wolves.affordance,
    Unsent,
    WolvesError,
    "A letter did not go, and the tool was not touched. `parcel` has it, with the lineage that was judged, and \
     `policy` and `flow` list what was in the way. If `is_handed_back`, nothing was, and the delivery said \
     `raise Unsent`. If not, it can have run all the same, and passed on what another `send` refused."
);

/// The means to use a tool: what it accepts, what it adds to an answer, and how to reach it. They are the
/// same for every agent.
///
/// Nothing here returns the handle, and only a delivery gets it. It is not a secret: whoever digs finds it.
#[pyclass(frozen, generic, module = "wolves.affordance")]
pub(crate) struct Means {
    /// Without the handle, because the garbage collector has to see that.
    means: kernel::Means<()>,
    handle: Py<PyAny>,
}

impl Drop for Means {
    fn drop(&mut self) {
        let handle = Python::try_attach(|py| mem::replace(&mut self.handle, py.None()));
        if let Some(handle) = handle {
            release(handle);
        }
    }
}

#[pymethods]
impl Means {
    /// Describe the tool `name`.
    ///
    /// `accepts` also says whether what is sent leaves the trust boundary. `emits` is the lineage of what the
    /// tool itself brings into an answer, such as that of a web page. A tool that remembers what one agent
    /// sent, and tells it to another, has to have that in `emits`, because nothing else knows of it.
    ///
    /// `requires` lists what an agent needs besides `TOOL_INVOKE`, such as `STORAGE_WRITE`. What leaves the
    /// trust boundary needs `DATA_EGRESS` anyway. With `MODEL_ROUTE`, a grant that has a ceiling for cost or
    /// tokens closes the way, because nothing here gives an estimate.
    #[new]
    #[pyo3(signature = (name, accepts, emits, handle, *, requires = Arg(CapabilitySet::EMPTY)))]
    fn new(
        name: Arg<ToolName>,
        accepts: Arg<lineage::Clearance>,
        emits: Arg<lineage::Lineage>,
        handle: Py<PyAny>,
        requires: Arg<CapabilitySet>,
    ) -> PyResult<Self> {
        let means = kernel::Means::new(name.0.0, accepts.0, emits.0, ()).checked()?;
        Ok(Self {
            means: means.requiring(requires.0),
            handle,
        })
    }

    #[getter]
    fn name(&self) -> &str {
        self.means.name()
    }

    #[getter]
    fn accepts(&self) -> Clearance {
        self.means.accepts().clone().into()
    }

    #[getter]
    fn emits(&self) -> Lineage {
        self.means.emits().clone().into()
    }

    /// Say what this tool offers an agent with `grant` that has read `trail`, in its `call`th call, from 1.
    ///
    /// This believes what the host says: nothing notices the trail of another agent, or a wrong count. It looks at
    /// the trail anew when it sends, but keeps this `grant` and this `call`. So after either has changed, ask again.
    fn affords(
        slf: Py<Self>,
        grant: Arg<Py<PolicyGrant>>,
        trail: Arg<Py<Trail>>,
        call: Arg<NonZeroU32>,
    ) -> Affordance {
        Affordance {
            means: slf,
            grant: grant.0,
            trail: trail.0,
            call: call.0,
            used: AtomicBool::new(false),
        }
    }

    /// It shows neither the handle nor a name.
    fn __repr__(&self) -> String {
        format!("{:?}", self.means)
    }

    // There is no `__clear__`, as for a tuple: any cycle also passes an object that can change.
    fn __traverse__(&self, visit: PyVisit<'_>) -> Result<(), PyTraverseError> {
        visit.call(&self.handle)
    }
}

/// What a tool offers one agent, from where that agent now stands. Whoever asks gets an answer for the trail as
/// it is then, so none goes stale. It is for one act, because it holds the number of the call.
#[pyclass(frozen, generic, module = "wolves.affordance")]
pub(crate) struct Affordance {
    means: Py<Means>,
    grant: Py<PolicyGrant>,
    trail: Py<Trail>,
    call: NonZeroU32,
    used: AtomicBool,
}

impl Affordance {
    fn at<'a>(&'a self, trail: &'a lineage::Trail) -> kernel::Affordance<'a, 'a, ()> {
        let means = &self.means.get().means;
        means.affords(&self.grant.get().0, trail, self.call)
    }

    /// Judges the letter, and calls `deliver` if it may go. A wrong letter does not use this up.
    fn act(&self, py: Python<'_>, sent: &Sent, deliver: &Py<PyAny>) -> PyResult<Ends> {
        let object = sent.value();
        let written = object.map(|letter| written(letter.bind(py))).transpose()?;
        let bytes = written.as_ref().map_or(&[][..], Written::as_bytes);
        if self.used.swap(true, Ordering::Relaxed) {
            let message = "an affordance is for one act, and the next call needs one of its own";
            return Err(refused("affordance_used", message));
        }
        // A copy, because a borrow would keep the delivery from raising the trail.
        let mut trail = lineage::Trail::new(self.trail.try_borrow(py)?.0.current().clone());

        let letter = Letter {
            bytes,
            deliver: deliver.bind(py),
            handle: &self.means.get().handle,
            object,
        };
        let letter = sent.close(&trail, letter);
        let end = self
            .at(&trail)
            .send(letter, |(), letter| Ok(letter.deliver()));
        let answer = match end {
            Ok(answer) => answer,
            Err(unsent) => return Back::new(py, &unsent, object).raise(py),
        };
        // Python tells only afterwards whether the letter was handed back, and maybe after a wait. So the
        // kernel is asked for the lineage of that end too. It comes as an error, but the type allows for both.
        let same = sent.close(&trail, bytes);
        let back = self
            .at(&trail)
            .send(same, |(), bytes| Err(kernel::Unsent::new(bytes)));
        let back = match back {
            Ok(unsent) => unsent.open(&mut trail),
            Err(unsent) => unsent,
        };
        Ok(Ends {
            answer: lineage::Parcel::new(answer.lineage().clone(), ()),
            back: Back::new(py, &back, object),
            end: answer.open(&mut trail),
        })
    }
}

#[pymethods]
impl Affordance {
    /// Whether anything at all could be sent. What is closed stays closed, whatever else the agent reads.
    /// It is about the tool and the agent, so it says the same after this was used.
    #[getter]
    fn is_open(&self, py: Python<'_>) -> PyResult<bool> {
        Ok(self.at(&self.trail.try_borrow(py)?.0).is_open())
    }

    /// What the policy has against it.
    #[getter]
    fn policy<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let policy = self.at(&self.trail.try_borrow(py)?.0).policy().to_vec();
        tuple(py, policy.into_iter().map(PolicyViolation))
    }

    /// What the clearance of the tool has against it.
    #[getter]
    fn flow<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let flow = violations(self.at(&self.trail.try_borrow(py)?.0).flow());
        tuple(py, flow.into_iter().map(FlowViolation))
    }

    /// Send `letter`, an exact `str` or `bytes`, and return the answer in a parcel. If the letter does not go,
    /// this raises `Unsent`.
    ///
    /// What this agent says goes as it is, and has the lineage of its trail. What comes from elsewhere, such as a
    /// page that it has not read, goes in its `Parcel`.
    ///
    /// This judges anew, with the size of the letter in UTF-8, and with its lineage joined with that of the
    /// trail. A text of more than 1,048,576 characters is too long for every policy, so it is not encoded, and
    /// counts as one byte more than that. The answer descends from both, and from what the tool adds. Nobody
    /// asks here what the call costs, so a host with a ceiling for cost or tokens still asks about those itself.
    ///
    /// `deliver` gets the handle and the letter itself, without its lineage, and no trail rises. So it is the end
    /// of the way, and what it gives to the tool has to be this letter and no more.
    ///
    /// What it returns is the answer. The handle must not get out by that, nor a copy of it: whoever has it can
    /// reach the tool without being asked anything. If `deliver` raises an `Exception`, that is dropped, as in
    /// `Parcel.map`. The tool may have been touched, so this too is an answer, and has no value. To hand the
    /// letter back before it has touched anything, `deliver` says `raise Unsent`. If it returns an awaitable, that is
    /// a `TypeError`, by which time it has run. A generator of `types.coroutine` passes for an answer.
    ///
    /// Any other exception goes through, such as a cancellation. The frames in its traceback have the bare letter, so
    /// do not log their variables.
    ///
    /// The lineage of the answer knows of the letter, the trail, and the tool. So `deliver` goes by nothing else,
    /// neither in what it returns nor in whether it hands the letter back. If it needs more, such as what is in
    /// another parcel, send the letter in a parcel that has the lineage of that, too. Python cannot check this, and an
    /// answer can come out with too low a lineage.
    ///
    /// How this ends is something read, too. It descends from the letter that was sent, since it depends on how
    /// long that is and on what the delivery makes of it. If the delivery passed on the `Unsent` of another
    /// `send`, it also descends from what that one judged, which is in `unsent.parcel.lineage`. And if a delivery
    /// decided by what only its tool knows, such as whether it is busy, it also descends from the `emits` of that
    /// tool, which is in no lineage of an `Unsent`. Whatever a host does because of it has these lineages:
    ///
    /// * Before it tells the agent of an `Unsent`, it raises the trail of that agent by `unsent.parcel.lineage`,
    ///   and before it tells of an answer, by the lineage of the parcel that was sent, if there was one. In both
    ///   cases it also raises it by `emits`, if a delivery decided so.
    /// * Before it sends the letter to another tool instead, it raises `unsent.parcel` by that `emits`. To try
    ///   the same tool again needs nothing, since that knows already.
    ///
    /// If `unsent.is_handed_back` is false, `deliver` can have run all the same, and passed on what another
    /// `send` refused.
    fn send(&self, py: Python<'_>, letter: Arg<Sent>, deliver: Arg<Callable>) -> PyResult<Parcel> {
        let ends = self.act(py, &letter.0, &deliver.0.0)?;
        if let Ok(answer) = &ends.end
            && let Some(method) = special(answer.bind(py), intern!(py, "__await__"))?
            && !method.is_none()
        {
            let message = "the delivery returned an awaitable, which is for `send_async`";
            return Err(PyTypeError::new_err(message));
        }
        ends.over(py)?.settle(py)
    }

    /// As `send`, for a `deliver` that returns an awaitable. This returns a coroutine, to be awaited once.
    ///
    /// Until then nothing happens, and this can still be used. The first step of the `await` looks at the trail,
    /// judges, calls `deliver`, and starts what that returned. After it the agent can read on, which does not
    /// change the lineage of the answer. How this ends is something read, as with `send`.
    ///
    /// A delivery can wait before it touches the tool. So from the first step on, the host drives the call
    /// whatever the agent reads: whether it goes on or is cancelled must not depend on what the agent has read
    /// since, or the tool could tell what that was. To cancel a call that is under way tells the tool so, and
    /// whoever does that does not know how it ended. An `Exception` that `deliver` raises then is dropped as well.
    ///
    /// Await or close each call before you let go of it, and let no delivery wait for anything while it is closed. Or
    /// else Python ends the call on its own. What it then reports by itself, to `sys.unraisablehook`, does not pass
    /// through here and can have the letter.
    fn send_async<'py>(
        slf: Bound<'py, Self>,
        letter: Arg<Sent>,
        deliver: Arg<Callable>,
    ) -> PyResult<Bound<'py, PyAny>> {
        let missing = || PyRuntimeError::new_err("the module is not imported");
        let send = SEND_ASYNC.get(slf.py()).ok_or_else(missing)?.bind(slf.py());
        send.call1((slf, letter.0, deliver.0.0))
    }

    /// It shows no name.
    fn __repr__(&self, py: Python<'_>) -> PyResult<String> {
        let trail = &self.trail.try_borrow(py)?.0;
        Ok(format!("{:?}", self.at(trail)))
    }

    // Neither the grant nor the trail holds another object.
    fn __traverse__(&self, visit: PyVisit<'_>) -> Result<(), PyTraverseError> {
        visit.call(&self.means)
    }
}

const NO_LETTER: &str = "expected an exact str or bytes, or a Parcel of one";

/// What `send` takes. It is a class only to be in the frame of the coroutine, and shows nothing there.
#[pyclass(frozen, module = "wolves.affordance")]
struct Sent(Source);

/// What comes without a parcel gets no lineage here, because only the trail knows it.
enum Source {
    Said(Py<PyAny>),
    Closed(Py<Parcel>),
}

#[pymethods]
impl Sent {
    // The other one is a text or bytes, so it is part of no cycle.
    fn __traverse__(&self, visit: PyVisit<'_>) -> Result<(), PyTraverseError> {
        match &self.0 {
            Source::Said(_) => Ok(()),
            Source::Closed(parcel) => visit.call(parcel),
        }
    }
}

impl Argument for Sent {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        if let Ok(parcel) = object.cast::<Parcel>() {
            return Ok(Self(Source::Closed(parcel.clone().unbind())));
        }
        if object.is_exact_instance_of::<PyString>() || object.is_exact_instance_of::<PyBytes>() {
            return Ok(Self(Source::Said(object.clone().unbind())));
        }
        Err(PyTypeError::new_err(NO_LETTER))
    }
}

impl Sent {
    fn value(&self) -> Option<&Py<PyAny>> {
        match &self.0 {
            Source::Said(letter) => Some(letter),
            Source::Closed(parcel) => parcel.get().value.as_ref(),
        }
    }

    /// The lineage that `value` has, if an agent with `trail` sends it.
    fn close<T>(&self, trail: &lineage::Trail, value: T) -> lineage::Parcel<T> {
        let trail = trail.current();
        match &self.0 {
            Source::Said(_) => lineage::Parcel::new(trail.clone(), value),
            Source::Closed(own) => {
                lineage::Parcel::new(own.get().parcel.lineage().join(trail), value)
            }
        }
    }
}

struct Callable(Py<PyAny>);

impl Argument for Callable {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        if !object.is_callable() {
            return Err(PyTypeError::new_err("expected a callable"));
        }
        Ok(Self(object.clone().unbind()))
    }
}

/// What the kernel gives to a delivery. It takes only a function that captures nothing, so whatever the call
/// needs is in here.
struct Letter<'a, 'py> {
    bytes: &'a [u8],
    deliver: &'a Bound<'py, PyAny>,
    handle: &'a Py<PyAny>,
    /// `None` for a parcel without a value.
    object: Option<&'a Py<PyAny>>,
}

impl AsRef<[u8]> for Letter<'_, '_> {
    fn as_ref(&self) -> &[u8] {
        self.bytes
    }
}

impl Letter<'_, '_> {
    fn deliver(self) -> PyResult<Py<PyAny>> {
        // As if the delivery had failed, so the answer has no value either, and only that says so.
        let missing = || PyException::new_err("there is no letter");
        let object = self.object.ok_or_else(missing)?;
        self.deliver.call1((self.handle, object)).map(Bound::unbind)
    }
}

/// The bytes of a letter.
enum Written<'py> {
    Whole(Bound<'py, PyBytes>),
    /// A text of more characters than any policy allows bytes. It is not worth a copy of any size.
    TooLong,
}

/// What stands for such a text, one byte past the limit.
static TOO_LONG: [u8; MAX_TOOL_ARG_BYTES + 1] = [0; MAX_TOOL_ARG_BYTES + 1];

impl Written<'_> {
    fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Whole(bytes) => bytes.as_bytes(),
            Self::TooLong => &TOO_LONG,
        }
    }
}

/// The bytes of a text are a copy, because CPython would keep them.
fn written<'py>(letter: &Bound<'py, PyAny>) -> PyResult<Written<'py>> {
    if let Ok(bytes) = letter.cast_exact::<PyBytes>() {
        return Ok(Written::Whole(bytes.clone()));
    }
    let text = letter
        .cast_exact::<PyString>()
        .map_err(|_| PyTypeError::new_err(NO_LETTER))?;
    if text.len()? > MAX_TOOL_ARG_BYTES {
        return Ok(Written::TooLong);
    }
    let bytes = text.encode_utf8();
    let bytes = bytes.map_err(|error| not_unicode(letter.py(), error))?;
    Ok(Written::Whole(bytes))
}

/// What a delivery came to, and the lineage that the kernel gives to each way that it can end.
struct Ends {
    end: PyResult<Py<PyAny>>,
    answer: lineage::Parcel<()>,
    back: Back,
}

impl Ends {
    /// Drops every `Exception`, because its frames have the bare letter.
    fn over(self, py: Python<'_>) -> PyResult<Over> {
        match self.end {
            Err(error) if error.is_instance_of::<Unsent>(py) => {
                self.back.after(error.value(py)).map(Over::Unsent)
            }
            end => Ok(Over::Answered(Parcel {
                parcel: self.answer,
                value: tolerated(py, end)?,
            })),
        }
    }
}

/// How a send ended, without anything that a delivery raised.
enum Over {
    Answered(Parcel),
    Unsent(Back),
}

impl Over {
    fn settle(self, py: Python<'_>) -> PyResult<Parcel> {
        match self {
            Self::Answered(parcel) => Ok(parcel),
            Self::Unsent(back) => back.raise(py),
        }
    }
}

/// A letter that did not go, and what was in the way.
struct Back {
    parcel: lineage::Parcel<()>,
    letter: Option<Py<PyAny>>,
    policy: Vec<wolves::PolicyViolation>,
    flow: Vec<lineage::FlowViolation>,
    text: String,
}

impl Back {
    fn new<T>(py: Python<'_>, unsent: &kernel::Unsent<T>, letter: Option<&Py<PyAny>>) -> Self {
        Self {
            parcel: lineage::Parcel::new(unsent.parcel().lineage().clone(), ()),
            letter: letter.map(|letter| letter.clone_ref(py)),
            policy: unsent.policy().to_vec(),
            flow: violations(unsent.flow()),
            text: unsent.to_string(),
        }
    }

    /// Adds what is in the `Unsent` that came out of the delivery. If another `send` raised it, that has judged
    /// too. Anybody can change its attributes, so one that is not of the right type counts as absent. Reasons
    /// without their parcel can descend from anything.
    fn after(mut self, error: &Bound<'_, PyBaseException>) -> PyResult<Self> {
        let py = error.py();
        let read = |name| tolerated(py, error.getattr(name));
        let parcel = read(intern!(py, "parcel"))?;
        self.policy = members(read(intern!(py, "policy"))?, POLICY_KINDS);
        self.flow = members(read(intern!(py, "flow"))?, FLOW_KINDS);
        if let Some(Ok(parcel)) = parcel.as_ref().map(|parcel| parcel.cast::<Parcel>()) {
            self.parcel = self.parcel.raised(parcel.get().parcel.lineage());
        } else if !(self.policy.is_empty() && self.flow.is_empty()) {
            self.parcel = self.parcel.raised(&lineage::Lineage::TOP);
        }

        // As the kernel writes it. The text of the other one can be anything.
        let mut reasons: Vec<_> = self.policy.iter().map(ToString::to_string).collect();
        if !self.flow.is_empty() {
            let flow: Vec<_> = self.flow.iter().map(ToString::to_string).collect();
            reasons.push(format!("flow denied: {}", flow.join("; ")));
        }
        if !reasons.is_empty() {
            self.text = format!("unsent: {}", reasons.join("; "));
        }
        Ok(self)
    }

    fn raise<T>(self, py: Python<'_>) -> PyResult<T> {
        let error = coded(Unsent::new_err(self.text), "unsent");
        let value = error.value(py);
        let is_handed_back = self.policy.is_empty() && self.flow.is_empty();
        value.setattr(intern!(py, "is_handed_back"), is_handed_back)?;
        let policy = self.policy.into_iter().map(PolicyViolation);
        value.setattr(intern!(py, "policy"), tuple(py, policy)?)?;
        let flow = self.flow.into_iter().map(FlowViolation);
        value.setattr(intern!(py, "flow"), tuple(py, flow)?)?;
        let parcel = Parcel {
            parcel: self.parcel,
            value: self.letter,
        };
        value.setattr(intern!(py, "parcel"), parcel)?;
        Err(error)
    }
}

fn violations(denial: Option<&FlowDenial>) -> Vec<lineage::FlowViolation> {
    let violations = denial.map(FlowDenial::violations);
    violations.into_iter().flatten().collect()
}

/// How many kinds of a violation there are. The kernel names each at most once, so no genuine tuple is longer.
const POLICY_KINDS: usize = 15;
const FLOW_KINDS: usize = 4;

/// The elements of a tuple that stand for a `T`. One that is longer than `most` was made by somebody else, and is
/// not copied.
fn members<T: Argument>(tuple: Option<Bound<'_, PyAny>>, most: usize) -> Vec<T> {
    let tuple = tuple.and_then(|tuple| tuple.cast_into_exact::<PyTuple>().ok());
    let members = tuple.filter(|tuple| tuple.len() <= most);
    let members = members.into_iter().flatten();
    members.filter_map(|member| T::read(&member).ok()).collect()
}

/// Drops an `Exception`, which may quote a letter or an answer. Any other is about the program.
fn tolerated<T>(py: Python<'_>, result: PyResult<T>) -> PyResult<Option<T>> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error) if error.is_instance_of::<PyException>(py) => Ok(None),
        Err(error) => Err(error),
    }
}

/// The special method `name` of `object`, as Python finds it: in the `__dict__` of a class in the MRO of its type,
/// and nowhere else. A metaclass has one for the class itself, and a descriptor need not show it on the class.
///
/// This asks no metaclass and binds nothing. So it tells an `async def` from a plain function, and only `await`
/// knows whether it takes the object.
fn special<'py>(
    object: &Bound<'py, PyAny>,
    name: &Bound<'py, PyString>,
) -> PyResult<Option<Bound<'py, PyAny>>> {
    let py = object.py();
    let find = || -> PyResult<Option<Bound<'py, PyAny>>> {
        // As `type` itself reads them, because a metaclass can answer with something else.
        let of_type = py.get_type::<PyType>().getattr(intern!(py, "__dict__"))?;
        let mro = of_type.get_item(intern!(py, "__mro__"))?;
        let dict = of_type.get_item(intern!(py, "__dict__"))?;
        let get = intern!(py, "__get__");
        for class in mro.call_method1(get, (object.get_type(),))?.try_iter()? {
            let own = dict.call_method1(get, (class?,))?;
            if own.contains(name)? {
                return own.get_item(name).map(Some);
            }
        }
        Ok(None)
    };
    // The names in a class can be of a class of their own, which Python asks whether they are equal.
    Ok(tolerated(py, find())?.flatten())
}

/// Whether this is a generator that `await` takes, as `types.coroutine` makes them. Its code says so.
fn is_old_coroutine(object: &Bound<'_, PyAny>) -> PyResult<bool> {
    const CO_ITERABLE_COROUTINE: u32 = 0x100;
    let py = object.py();
    let generator = py
        .import(intern!(py, "types"))?
        .getattr(intern!(py, "GeneratorType"))?;
    if !object.get_type().is(&generator) {
        return Ok(false);
    }
    let code = object.getattr(intern!(py, "gi_code"))?;
    let flags: u32 = code.getattr(intern!(py, "co_flags"))?.extract()?;
    Ok(flags & CO_ITERABLE_COROUTINE != 0)
}

/// What `send_async` returns. It is a coroutine of Python, so whatever can happen to one, such as a second
/// `await`, a `throw`, or its end while it waits, is as Python has it. The stable ABI has no other way to make one.
const COROUTINE: &CStr = c"\
async def send_async(here, letter, deliver):
    call = begin(here, letter, deliver)
    if call.waits():
        try:
            call.returned(await call.awaited())
        except Exception as error:
            call.raised(error)
    # Not in the handler, where Python would keep the error as the context of the next one. Nor does a
    # variable hold anything bare, because an `Unsent` has this frame in its traceback.
    return call.settle()
";

static SEND_ASYNC: PyOnceLock<Py<PyAny>> = PyOnceLock::new();

/// The first step.
#[pyfunction]
fn begin(
    py: Python<'_>,
    here: Py<Affordance>,
    letter: Py<Sent>,
    deliver: Py<PyAny>,
) -> PyResult<Call> {
    let ends = here.get().act(py, letter.get(), &deliver)?;
    let Ok(answer) = &ends.end else {
        return ends.over(py).map(|over| Call(Some(Stage::Over(over))));
    };
    let answer = answer.bind(py);
    if special(answer, intern!(py, "__await__"))?.is_none() && !is_old_coroutine(answer)? {
        let message = "the delivery returned no awaitable, so it is for `send`";
        return Err(PyTypeError::new_err(message));
    }
    Ok(Call(Some(Stage::Waits(ends))))
}

/// A call of `send_async` that is under way, for its coroutine. `None` once it is settled.
///
/// This never keeps an exception. The frames of one lead to the coroutine and back to this, and a cycle through an
/// exception that Rust holds is one that the collector of Python does not see.
#[pyclass(module = "wolves.affordance")]
struct Call(Option<Stage>);

enum Stage {
    /// Its `end` is the awaitable, or `None` once that is taken.
    Waits(Ends),
    Over(Over),
}

impl Call {
    fn end(&mut self, py: Python<'_>, end: PyResult<Py<PyAny>>) -> PyResult<()> {
        let Some(Stage::Waits(ends)) = self.0.take() else {
            return Err(PyRuntimeError::new_err("the call is over"));
        };
        self.0 = Some(Stage::Over(Ends { end, ..ends }.over(py)?));
        Ok(())
    }
}

#[pymethods]
impl Call {
    fn waits(&self) -> bool {
        matches!(self.0, Some(Stage::Waits(_)))
    }

    fn awaited(&mut self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        match &mut self.0 {
            Some(Stage::Waits(ends)) => mem::replace(&mut ends.end, Ok(py.None())),
            _ => Err(PyRuntimeError::new_err("the call is over")),
        }
    }

    fn returned(&mut self, py: Python<'_>, answer: Py<PyAny>) -> PyResult<()> {
        self.end(py, Ok(answer))
    }

    fn raised(&mut self, error: Bound<'_, PyAny>) -> PyResult<()> {
        let py = error.py();
        self.end(py, Err(PyErr::from_value(error)))
    }

    fn settle(&mut self, py: Python<'_>) -> PyResult<Parcel> {
        match self.0.take() {
            Some(Stage::Over(over)) => over.settle(py),
            _ => Err(PyRuntimeError::new_err("the call is not over")),
        }
    }

    // A letter is a text or bytes, so it is part of no cycle.
    fn __traverse__(&self, visit: PyVisit<'_>) -> Result<(), PyTraverseError> {
        match &self.0 {
            Some(Stage::Waits(Ends { end: Ok(value), .. })) => visit.call(value),
            Some(Stage::Over(Over::Answered(parcel))) => visit.call(parcel.value.as_ref()),
            _ => Ok(()),
        }
    }

    fn __clear__(&mut self) {
        self.0 = None;
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("Unsent", m.py().get_type::<Unsent>())?;
    m.add_class::<Means>()?;
    m.add_class::<Affordance>()?;

    // Now and not in the first call, whose caller could have builtins of its own that this would keep.
    let py = m.py();
    let globals = PyDict::new(py);
    globals.set_item("__name__", "wolves.affordance")?;
    globals.set_item("begin", wrap_pyfunction!(begin, py)?)?;
    let file = c"<wolves.affordance>";
    PyCode::compile(py, COROUTINE, file, PyCodeInput::File)?.run(Some(&globals), None)?;
    let send = globals.as_any().get_item("send_async")?.unbind();
    SEND_ASYNC.get_or_init(py, || send);
    Ok(())
}
