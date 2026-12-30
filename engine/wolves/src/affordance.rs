//! What a tool offers one agent, from where that agent now stands.
//!
//! A host asks two things before a tool gets anything: whether the agent may use it, and whether what the
//! agent has read may go there. This asks the same two, in one place, and adds no rule of its own.
//! It does not know what a call costs, nor what a scanner found. A host with a ceiling for cost or tokens still
//! asks about those itself, and stops by itself what its scanner blocks. Nothing here says that a letter was
//! masked, so nothing [`Confidential`](crate::policy::DataClassification::Confidential) leaves the boundary this way.
//!
//! [`Means`] are the tool's side of a call: how it is reached and what it accepts, the same for every agent. The
//! agent's side is its permissions, what it has read, and which call this is. An [`Affordance`] is both
//! together, for one call. A host asks for it when it tells an agent what there is to do, so that the agent
//! sees what is open before it writes anything. To send then judges what was written:
//!
//! ```
//! use core::num::NonZeroU32;
//! use wolves::affordance::Means;
//! use wolves::lineage::{Clearance, Integrity, Lineage, Parcel, Reach, SourceName, Sources, Trail};
//! use wolves::policy::{Capability, CapabilitySet, DataClassification, PolicyGrant, PrincipalId, ToolPolicy};
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! // A tool that stays within the boundary, and must not learn of the payroll.
//! let payroll = Sources::from(SourceName::new("payroll")?);
//! let accepts = Clearance::new(DataClassification::Internal, Integrity::Untrusted, payroll.clone(), Reach::Local);
//! let notes = Means::new("notes.add", accepts, Lineage::PRISTINE, String::from("notes: "))?;
//!
//! let mut grant = PolicyGrant::deny_all(PrincipalId::new("agent")?);
//! grant.capabilities = CapabilitySet::from_atom(Capability::ToolInvoke);
//! grant.tool_policy = ToolPolicy::allow_only(["notes.add"], 1024)?;
//! let mut trail = Trail::new(Lineage::PRISTINE);
//! let call = NonZeroU32::MIN;
//!
//! let here = notes.affords(&grant, &trail, call);
//! let answer = here.send("buy bread", |notes, text| Ok(format!("{notes}{text}")))?;
//! assert_eq!(answer.open(&mut trail), "notes: buy bread");
//!
//! // Once the agent has read the payroll, the way is closed, and it can see that before it tries.
//! let salaries = Lineage::new(DataClassification::Internal, Integrity::Trusted, payroll);
//! Parcel::new(salaries, "...").open(&mut trail);
//! assert!(!notes.affords(&grant, &trail, call).is_open());
//! # Ok(())
//! # }
//! ```
//!
//! Nobody gets a yes to keep, because it would go stale: the agent reads on, or loses a permission. Whoever
//! has to wait keeps the parcel, and looks again. That says nothing of whether the letter is still true.

use alloc::{boxed::Box, string::String, vec::Vec};
use core::{fmt, num::NonZeroU32};

use crate::{
    lineage::{Clearance, FlowDenial, Lineage, Parcel, Reach, Trail},
    policy::{
        Capability, CapabilitySet, PolicyGrant, PolicyRequest, PolicyViolation, ToolPolicyError,
        evaluate, is_valid_tool_name,
    },
};

/// The means to use a tool: what it accepts, what it adds to an answer, and how to reach it.
///
/// They are the same for every agent, so nothing of an agent is in here. `H` is whatever a delivery needs to
/// reach the tool. Nothing here returns it, and a delivery must not either, nor a copy or a reference in its
/// answer: whoever has it can reach the tool without being asked anything.
///
/// ```compile_fail,E0616
/// fn around<H>(means: &wolves::affordance::Means<H>) -> &H {
///     &means.handle
/// }
/// ```
pub struct Means<H> {
    name: String,
    accepts: Clearance,
    emits: Lineage,
    requires: CapabilitySet,
    handle: H,
}

impl<H> Means<H> {
    /// Describes the tool `name`.
    ///
    /// `accepts` also says whether what is sent leaves the trust boundary. `emits` is the lineage of what the
    /// tool itself brings into an answer, such as that of a web page. A tool that remembers what one agent sent,
    /// and tells it to another, has to have that in `emits`, because nothing else knows of it.
    ///
    /// # Errors
    ///
    /// [`ToolPolicyError::InvalidToolName`], for a name that no policy could allow.
    pub fn new(
        name: impl AsRef<str>,
        accepts: Clearance,
        emits: Lineage,
        handle: H,
    ) -> Result<Self, ToolPolicyError> {
        let name = name.as_ref();
        if !is_valid_tool_name(name) {
            return Err(ToolPolicyError::InvalidToolName { len: name.len() });
        }
        Ok(Self {
            name: String::from(name),
            accepts,
            emits,
            requires: CapabilitySet::from_atom(Capability::ToolInvoke),
            handle,
        })
    }

    /// Adds what an agent needs besides [`Capability::ToolInvoke`], such as [`Capability::StorageWrite`] for
    /// a tool that writes to storage. What leaves the trust boundary needs [`Capability::DataEgress`] anyway.
    ///
    /// With [`Capability::ModelRoute`], a grant that has a ceiling for cost or tokens closes the way, because
    /// nothing here gives an estimate.
    #[must_use]
    pub fn requiring(mut self, capabilities: CapabilitySet) -> Self {
        self.requires = self.requires.union(capabilities);
        self
    }

    /// Returns the name of the tool.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns what the tool accepts.
    pub const fn accepts(&self) -> &Clearance {
        &self.accepts
    }

    /// Returns the lineage of what the tool adds to an answer.
    pub const fn emits(&self) -> &Lineage {
        &self.emits
    }

    /// Says what this tool offers an agent with `grant` that has read `trail`, in its `call`th call.
    ///
    /// It judges the least that anybody could send, which is nothing. So what is closed here is closed for
    /// every parcel, and stays closed whatever else the agent reads. That makes it safe to show an agent only
    /// what is open to it.
    ///
    /// This believes what the host says: nothing notices the trail of another agent, or a wrong count.
    pub fn affords<'a>(
        &self,
        grant: &'a PolicyGrant,
        trail: &'a Trail,
        call: NonZeroU32,
    ) -> Affordance<'_, 'a, H> {
        Affordance {
            reasons: self.judge(grant, trail.current(), 0, call),
            means: self,
            grant,
            trail,
            call,
        }
    }

    /// Asks the policy and the clearance, and decides nothing itself.
    fn judge(
        &self,
        grant: &PolicyGrant,
        lineage: &Lineage,
        bytes: usize,
        call: NonZeroU32,
    ) -> Reasons {
        let request = PolicyRequest {
            tool_name: Some(&self.name),
            tool_arg_bytes: Some(bytes),
            tool_call_count: Some(call),
            ..PolicyRequest::new(
                self.requires,
                lineage.confidentiality(),
                self.accepts.reach() == Reach::External,
            )
        };
        Reasons {
            policy: evaluate(grant, &request, None).violations().to_vec(),
            flow: self.accepts.admit(lineage).err(),
        }
    }

    /// Gives what came of a delivery its lineage.
    fn settle<T, R>(
        &self,
        lineage: &Lineage,
        end: Result<R, Unsent<T>>,
    ) -> Result<Parcel<R>, Unsent<T>> {
        match end {
            Ok(answer) => Ok(Parcel::new(lineage.join(&self.emits), answer)),
            Err(unsent) => Err(unsent.under(lineage)),
        }
    }
}

/// Shows neither the handle nor a name. A valid name of a tool can look like a credential.
impl<H> fmt::Debug for Means<H> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Means")
            .field("reach", &self.accepts.reach())
            .finish_non_exhaustive()
    }
}

/// What a tool offers one agent, from where that agent now stands. If that is nothing, it says why.
///
/// It borrows the trail. So an agent that reads on has to look again:
///
/// ```compile_fail,E0502
/// use wolves::affordance::Means;
/// use wolves::lineage::{Parcel, Trail};
/// use wolves::policy::PolicyGrant;
///
/// fn stale(means: &Means<()>, grant: &PolicyGrant, trail: &mut Trail, page: Parcel<String>) -> bool {
///     let here = means.affords(grant, trail, core::num::NonZeroU32::MIN);
///     page.open(trail);
///     here.is_open()
/// }
/// ```
///
/// It is for one act, because it holds the number of the call:
///
/// ```compile_fail,E0382
/// use wolves::affordance::Affordance;
/// use wolves::lineage::Parcel;
///
/// fn twice(here: Affordance<'_, '_, ()>, one: Parcel<String>, two: Parcel<String>) {
///     let _ = here.send(one, |_, _| Ok(()));
///     let _ = here.send(two, |_, _| Ok(()));
/// }
/// ```
#[must_use = "to look does nothing by itself"]
pub struct Affordance<'f, 'a, H> {
    means: &'f Means<H>,
    grant: &'a PolicyGrant,
    trail: &'a Trail,
    call: NonZeroU32,
    reasons: Reasons,
}

impl<'f, H> Affordance<'f, '_, H> {
    /// Says whether anything at all could be sent.
    pub fn is_open(&self) -> bool {
        self.reasons.is_empty()
    }

    /// Returns what the policy has against it.
    pub fn policy(&self) -> &[PolicyViolation] {
        &self.reasons.policy
    }

    /// Returns what the clearance of the tool has against it.
    pub const fn flow(&self) -> Option<&FlowDenial> {
        self.reasons.flow.as_ref()
    }

    /// Sends a letter, and returns the answer in a parcel.
    ///
    /// What this agent says goes as it is, and has the lineage of its trail. What comes from elsewhere, such as a
    /// page that it has not read, goes in its [`Parcel`].
    ///
    /// This judges anew, with the size of the letter, and with its lineage joined with that of the trail. An
    /// answer descends from both, and from what the tool adds.
    ///
    /// `deliver` returns
    ///
    /// * `Ok`, once it has touched the tool, whatever came of that. An error of the tool is an answer.
    /// * `Err` with [`Unsent::new`], to hand the letter back before it has touched anything.
    ///
    /// It gets the handle, which must not get out by the answer. It gets the letter itself, without its lineage,
    /// and no trail rises. So it is the end of the way: a delivery that sent the letter on to other [`Means`]
    /// would have lost the lineage. Whoever wants that sends the parcel, from outside.
    ///
    /// The bytes of the letter have to be the whole of what the delivery gives to the tool, because the policy
    /// judges how many there are. So a structured letter is written out before, and shows that as its bytes. Its
    /// `as_ref` runs before anything is judged, so it must do nothing else.
    ///
    /// `deliver` is a function or a closure that captures nothing. What else it needs is in the handle, or in
    /// the letter, beside its bytes.
    ///
    /// How it ends is something read, too. It descends from the letter that was sent, since it depends on how
    /// long that is and on what the delivery makes of it. If the delivery passed on the [`Unsent`] of
    /// another send, it also descends from what that one judged, which is in the lineage of that parcel. And if a
    /// delivery decided by what only its tool knows, such as whether it is busy, it also descends from the
    /// [`Means::emits`] of that tool, which is in no lineage of an [`Unsent`]. Whatever a host does because of it
    /// has these lineages:
    ///
    /// * Before it tells the agent of an [`Unsent`], it raises the trail of that agent by the lineage of
    ///   [`Unsent::parcel`], and before it tells of an answer, by that of the parcel that was sent, if there was
    ///   one. In both cases it also raises it by `emits`, if a delivery decided so.
    /// * Before it sends the letter to another tool instead, it raises the parcel by that `emits`. To try the
    ///   same tool again needs nothing, since that knows already.
    ///
    /// # Errors
    ///
    /// [`Unsent`], with the letter in its parcel. The tool was not touched.
    pub fn send<T: AsRef<[u8]>, R>(
        self,
        letter: impl Letter<T>,
        deliver: fn(&H, T) -> Result<R, Unsent<T>>,
    ) -> Result<Parcel<R>, Unsent<T>> {
        let (means, lineage, letter) = self.begin(letter)?;
        means.settle(&lineage, deliver(&means.handle, letter))
    }

    /// As [`Self::send`], also in what the end of it says, for a delivery that is awaited.
    ///
    /// Nothing happens before the first poll. Until the answer is there the future borrows the trail, so
    /// several calls can be under way together, and the agent reads on after them:
    ///
    /// ```compile_fail,E0502
    /// use wolves::affordance::Means;
    /// use wolves::lineage::{Parcel, Trail};
    /// use wolves::policy::PolicyGrant;
    ///
    /// async fn meanwhile(means: &Means<()>, grant: &PolicyGrant, trail: &mut Trail, page: Parcel<String>) {
    ///     let here = means.affords(grant, trail, core::num::NonZeroU32::MIN);
    ///     let call = here.send_async("hi", |(), _| async { Ok(()) });
    ///     page.open(trail);
    ///     let _ = call.await;
    /// }
    /// ```
    ///
    /// Otherwise the future would be a yes to keep: whether it is polled at all could tell the tool what was
    /// read in the meantime. For a call that goes on while the agent does, let the delivery of [`Self::send`]
    /// start it, and answer with what waits for its end.
    ///
    /// Whoever drops the future does not know how the call ended. It may have touched the tool.
    ///
    /// # Errors
    ///
    /// As [`Self::send`].
    pub async fn send_async<T, R, F>(
        self,
        letter: impl Letter<T>,
        deliver: fn(&'f H, T) -> F,
    ) -> Result<Parcel<R>, Unsent<T>>
    where
        T: AsRef<[u8]>,
        F: Future<Output = Result<R, Unsent<T>>>,
    {
        let (means, lineage, letter) = self.begin(letter)?;
        means.settle(&lineage, deliver(&means.handle, letter).await)
    }

    /// Judges the letter, and takes it out for the delivery alone.
    fn begin<T: AsRef<[u8]>>(
        self,
        letter: impl Letter<T>,
    ) -> Result<(&'f Means<H>, Lineage, T), Unsent<T>> {
        let (lineage, letter) = take(letter.close(self.trail));
        let bytes = letter.as_ref().len();
        let reasons = self.means.judge(self.grant, &lineage, bytes, self.call);
        if reasons.is_empty() {
            return Ok((self.means, lineage, letter));
        }
        Err(Unsent(Box::new(Held {
            reasons,
            judged: true,
            parcel: Parcel::new(lineage, letter),
        })))
    }
}

impl<H> fmt::Debug for Affordance<'_, '_, H> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Affordance")
            .field("means", &self.means)
            .field("policy", &self.reasons.policy)
            .field("flow", &self.reasons.flow)
            .finish_non_exhaustive()
    }
}

/// What can be sent: anything that shows its bytes, or a [`Parcel`] of that. Nobody has to write this name.
///
/// ```compile_fail,E0277
/// use wolves::affordance::{Affordance, Letter};
///
/// fn send(here: Affordance<'_, '_, ()>, number: u32) {
///     let _ = here.send(number, |(), _: u32| Ok(()));
/// }
/// ```
pub trait Letter<T>: sealed::Close<T> {}

impl<T, L: sealed::Close<T>> Letter<T> for L {}

mod sealed {
    use super::{Parcel, Trail};

    pub trait Close<T> {
        /// Joins in the lineage of whoever sends it. A bound on `Letter` lets others call this, too, so it asks for
        /// the trail and never gives a parcel without that.
        fn close(self, trail: &Trail) -> Parcel<T>;
    }

    impl<T: AsRef<[u8]>> Close<T> for T {
        fn close(self, trail: &Trail) -> Parcel<T> {
            Parcel::new(trail.current().clone(), self)
        }
    }

    impl<T> Close<T> for Parcel<T> {
        fn close(self, trail: &Trail) -> Self {
            self.raised(trail.current())
        }
    }
}

/// A letter that did not go, still in its parcel, and what was in the way. The tool was not touched.
///
/// The parcel has the lineage that was judged, which is that of the letter joined with that of the trail.
///
/// An error of a tool cannot pass for one, not even an error of the type of the letter. Otherwise what was
/// half done would look undone, and be done twice:
///
/// ```compile_fail,E0308
/// use wolves::affordance::Affordance;
/// use wolves::lineage::Parcel;
///
/// fn mail(_: &(), letter: String) -> Result<u32, String> {
///     Err(format!("{letter} went to one of two"))
/// }
/// fn send(here: Affordance<'_, '_, ()>, letter: Parcel<String>) {
///     let _ = here.send(letter, mail);
/// }
/// ```
pub struct Unsent<T>(Box<Held<T>>);

/// In a box, so that a delivery that nearly always returns `Ok` does not carry the room for this around.
struct Held<T> {
    reasons: Reasons,
    /// Whether the parcel has the lineage that was judged.
    judged: bool,
    parcel: Parcel<T>,
}

impl<T> Unsent<T> {
    /// Hands a letter back from within a delivery, before that has touched anything.
    ///
    /// It has to be the letter that came in. What the tool adds is not in the lineage that this gets, so an
    /// answer of the tool must not go out this way.
    ///
    /// Until [`Affordance::send`] gives it the lineage that was judged, the letter has the highest one there is.
    pub fn new(letter: T) -> Self {
        Self(Box::new(Held {
            reasons: Reasons {
                policy: Vec::new(),
                flow: None,
            },
            judged: false,
            parcel: Parcel::new(Lineage::TOP, letter),
        }))
    }

    /// Returns what the policy has against it.
    pub fn policy(&self) -> &[PolicyViolation] {
        &self.0.reasons.policy
    }

    /// Returns what the clearance of the tool has against it.
    pub const fn flow(&self) -> Option<&FlowDenial> {
        self.0.reasons.flow.as_ref()
    }

    /// Says whether nothing was in the way. What [`Affordance::send`] returns was then handed back by the
    /// delivery. One that a delivery has just made, and that nothing has judged, says so too.
    ///
    /// A delivery that uses a `send` itself, and passes on what that refused, has run although this says no.
    ///
    /// Whether the letter is still true later on, only whoever wrote it can say. To look again judges the
    /// agent, and not what the letter was made from.
    pub fn is_handed_back(&self) -> bool {
        self.0.reasons.is_empty()
    }

    /// Returns the letter, still in its parcel.
    pub const fn parcel(&self) -> &Parcel<T> {
        &self.0.parcel
    }

    /// Takes the letter, still in its parcel.
    pub fn into_parcel(self) -> Parcel<T> {
        self.0.parcel
    }

    /// What comes out of a delivery may be of another `send` within it. Then it was judged there too, and has
    /// both lineages.
    fn under(self, lineage: &Lineage) -> Self {
        let held = *self.0;
        let parcel = if held.judged {
            held.parcel.raised(lineage)
        } else {
            Parcel::new(lineage.clone(), take(held.parcel).1)
        };
        Self(Box::new(Held {
            parcel,
            judged: true,
            ..held
        }))
    }
}

impl<T> fmt::Display for Unsent<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("unsent: ")?;
        if self.is_handed_back() {
            return f.write_str("the delivery handed it back");
        }
        for (index, violation) in self.policy().iter().enumerate() {
            let comma = if index > 0 { "; " } else { "" };
            write!(f, "{comma}{violation}")?;
        }
        match self.flow() {
            Some(denial) if self.policy().is_empty() => write!(f, "{denial}"),
            Some(denial) => write!(f, "; {denial}"),
            None => Ok(()),
        }
    }
}

/// Says what `Display` says: the reasons, with the length of the letter and what is wrong with its lineage, but
/// neither what is in it nor the name of a source.
impl<T> fmt::Debug for Unsent<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Unsent")
            .field(&format_args!("{self}"))
            .finish()
    }
}

impl<T> core::error::Error for Unsent<T> {}

/// What is in the way.
struct Reasons {
    policy: Vec<PolicyViolation>,
    flow: Option<FlowDenial>,
}

impl Reasons {
    fn is_empty(&self) -> bool {
        self.policy.is_empty() && self.flow.is_none()
    }
}

/// Opens a parcel for nobody: the trail is dropped, and what is in it goes on to a tool, or back into a parcel.
fn take<T>(parcel: Parcel<T>) -> (Lineage, T) {
    let lineage = parcel.lineage().clone();
    let value = parcel.open(&mut Trail::new(lineage.clone()));
    (lineage, value)
}

#[cfg(test)]
mod tests {
    use alloc::{
        collections::{BTreeMap, BTreeSet},
        format,
        string::ToString,
        vec,
    };
    use core::{
        cell::RefCell,
        future::{poll_fn, ready},
        pin::pin,
        task::{Context, Poll, Waker},
    };

    use proptest::{collection, prelude::*, sample::subsequence};

    use super::*;
    use crate::{
        capability::{
            BudgetCeiling,
            DataClassification::{self, Confidential, Internal, Public, Restricted},
            MAX_TOOL_NAME_BYTES, PrincipalId, ToolPolicy,
        },
        lineage::tests::{lineage, lineages, sources},
        spoor::Integrity::{self, Trusted, Untrusted},
    };

    const TOOL: &str = "mail.send";
    const FIRST: NonZeroU32 = NonZeroU32::MIN;

    fn grant(capabilities: &[Capability], tools: &[&str]) -> PolicyGrant {
        let mut grant = PolicyGrant::deny_all(PrincipalId::new("agent").unwrap());
        grant.capabilities = CapabilitySet::from_slice(capabilities);
        grant.max_egress_classification = Internal;
        grant.tool_policy = ToolPolicy::allow_only(tools.iter().copied(), 8).unwrap();
        grant
    }

    fn may_mail() -> PolicyGrant {
        grant(&[Capability::ToolInvoke, Capability::DataEgress], &[TOOL])
    }

    /// Mail leaves the boundary, and must not have anything of the payroll.
    fn mail<H>(handle: H) -> Means<H> {
        let accepts = Clearance::new(Internal, Untrusted, sources(&["payroll"]), Reach::External);
        Means::new(TOOL, accepts, lineage(Public, Untrusted, &["mail"]), handle).unwrap()
    }

    fn letter(text: &str) -> Parcel<&str> {
        Parcel::new(lineage(Public, Trusted, &["notes"]), text)
    }

    fn at(trail: &Lineage) -> Trail {
        Trail::new(trail.clone())
    }

    fn poll<T>(future: impl Future<Output = T>) -> T {
        match pin!(future).poll(&mut Context::from_waker(Waker::noop())) {
            Poll::Ready(value) => value,
            Poll::Pending => panic!("it waits for nothing"),
        }
    }

    #[test]
    fn an_answer_descends_from_the_letter_the_trail_and_the_tool() {
        let means = mail(String::from("sent "));
        let read = lineage(Internal, Trusted, &["diary"]);
        let (grant, trail) = (may_mail(), at(&read));
        let answer = means.affords(&grant, &trail, FIRST);
        let answer = answer.send(letter("hello"), |sent, text| Ok(format!("{sent}{text}")));
        let answer = answer.unwrap();
        let all = lineage(Internal, Untrusted, &["diary", "mail", "notes"]);
        assert_eq!(answer.lineage(), &all);
        assert_eq!(answer.open(&mut at(&Lineage::PRISTINE)), "sent hello");
    }

    #[test]
    fn a_closed_way_says_why_and_the_tool_is_not_touched() {
        let means = mail(RefCell::new(0));
        let payroll = lineage(Restricted, Untrusted, &["payroll"]);
        let cases = [
            (
                grant(&[Capability::ToolInvoke], &["notes.add"]),
                &payroll,
                3,
                true,
            ),
            (
                grant(
                    &[Capability::ToolInvoke, Capability::DataEgress],
                    &["notes.add"],
                ),
                &Lineage::PRISTINE,
                1,
                false,
            ),
            (may_mail(), &lineage(Public, Trusted, &["payroll"]), 0, true),
        ];
        for (grant, read, policy, flow) in cases {
            let trail = at(read);
            let here = means.affords(&grant, &trail, FIRST);
            assert!(!here.is_open());
            assert_eq!(
                (here.policy().len(), here.flow().is_some()),
                (policy, flow),
                "{here:?}"
            );
            let unsent = here.send(letter("hi"), |count, _| Ok(count.replace_with(|n| *n + 1)));
            let unsent = unsent.unwrap_err();
            assert_eq!(
                (unsent.policy().len(), unsent.flow().is_some()),
                (policy, flow)
            );
            assert!(!unsent.is_handed_back());
            let judged = read.join(&lineage(Public, Trusted, &["notes"]));
            assert_eq!(unsent.parcel().lineage(), &judged);
            assert_eq!(unsent.into_parcel().open(&mut at(read)), "hi");
        }
        assert_eq!(means.handle.take(), 0);
    }

    #[test]
    fn what_only_the_letter_shows_is_judged_when_it_is_sent() {
        let (means, grant, trail) = (mail(()), may_mail(), at(&Lineage::PRISTINE));
        let send = |parcel| {
            let here = means.affords(&grant, &trail, FIRST);
            assert!(here.is_open());
            here.send(parcel, |(), _: &str| Ok(())).err()
        };
        assert!(send(letter("8 bytes.")).is_none());
        let long = send(letter("9 bytes..")).unwrap();
        let too_large = PolicyViolation::ToolArgsTooLarge {
            actual_bytes: 9,
            max_bytes: 8,
        };
        assert_eq!(long.policy(), [too_large]);
        let secret = send(Parcel::new(
            lineage(Confidential, Trusted, &["payroll"]),
            "x",
        ))
        .unwrap();
        assert_eq!(secret.policy().len(), 2);
        assert!(secret.flow().is_some());
    }

    #[test]
    fn whether_it_leaves_the_boundary_is_for_the_tool_to_say() {
        let inside = Clearance::new(Internal, Untrusted, sources(&[]), Reach::Local);
        let inside = Means::new(TOOL, inside, Lineage::PRISTINE, ()).unwrap();
        let (grant, trail) = (
            grant(&[Capability::ToolInvoke], &[TOOL]),
            at(&Lineage::PRISTINE),
        );
        assert!(inside.affords(&grant, &trail, FIRST).is_open());
        assert!(!mail(()).affords(&grant, &trail, FIRST).is_open());
    }

    #[test]
    fn a_tool_can_require_more_than_to_be_called() {
        let inside = || {
            let accepts = Clearance::new(Internal, Untrusted, sources(&[]), Reach::Local);
            Means::new(TOOL, accepts, Lineage::PRISTINE, ()).unwrap()
        };
        let means = inside().requiring(CapabilitySet::from_atom(Capability::StorageWrite));
        let trail = at(&Lineage::PRISTINE);
        let caller = grant(&[Capability::ToolInvoke], &[TOOL]);
        let here = means.affords(&caller, &trail, FIRST);
        let missing = CapabilitySet::from_atom(Capability::StorageWrite);
        assert_eq!(
            here.policy(),
            [PolicyViolation::MissingCapabilities { missing }]
        );
        assert!(here.send(letter("hi"), |(), _| Ok(())).is_err());
        let writer = grant(&[Capability::ToolInvoke, Capability::StorageWrite], &[TOOL]);
        assert!(means.affords(&writer, &trail, FIRST).is_open());
        let mut capped = grant(&Capability::ALL, &[TOOL]);
        capped.budget.max_tokens = Some(1000);
        let model = CapabilitySet::from_atom(Capability::ModelRoute);
        let routed = inside().requiring(model);
        assert!(inside().affords(&capped, &trail, FIRST).is_open());
        assert!(!routed.affords(&capped, &trail, FIRST).is_open());
        // It adds, and takes nothing off.
        let means = means.requiring(CapabilitySet::EMPTY);
        let none = grant(&[Capability::StorageWrite], &[TOOL]);
        assert!(!means.affords(&caller, &trail, FIRST).is_open());
        assert!(!means.affords(&none, &trail, FIRST).is_open());
    }

    #[test]
    fn to_learn_how_a_send_ended_is_to_have_read_something() {
        let accepts = Clearance::new(Internal, Untrusted, sources(&[]), Reach::Local);
        let archive = Means::new(TOOL, accepts, Lineage::PRISTINE, ()).unwrap();
        let (mail, grant) = (mail(()), may_mail());
        let payroll = lineage(Internal, Trusted, &["payroll"]);
        let ends = |text: &'static str| {
            let trail = at(&Lineage::PRISTINE);
            let here = archive.affords(&grant, &trail, FIRST);
            here.send(Parcel::new(payroll.clone(), text), |(), text| match text {
                "" => Err(Unsent::new(text)),
                _ => Ok(()),
            })
        };
        // An agent that never opened the parcel could tell these apart, and mail what it learned.
        assert!(ends("raise").is_ok());
        assert!(ends("").unwrap_err().is_handed_back());
        assert!(matches!(
            ends("no raise at all").unwrap_err().policy(),
            [PolicyViolation::ToolArgsTooLarge {
                actual_bytes: 15,
                ..
            }]
        ));
        let mut trail = at(&Lineage::PRISTINE);
        assert!(mail.affords(&grant, &trail, FIRST).is_open());
        // So its host raises the trail first, and then the way is closed.
        trail.raise(&payroll);
        assert!(!mail.affords(&grant, &trail, FIRST).is_open());
        // What it wrote itself has the lineage of its trail, and that raises nothing.
        assert_eq!(trail.raise(&trail.current().clone()), None);
    }

    #[test]
    fn to_learn_what_a_tool_decided_is_to_have_read_something() {
        let accepts = Clearance::new(Internal, Untrusted, sources(&[]), Reach::Local);
        let knows = lineage(Internal, Trusted, &["payroll"]);
        let busy = Means::new(TOOL, accepts, knows, true).unwrap();
        let (mail, grant) = (mail(()), may_mail());
        let mut trail = at(&Lineage::PRISTINE);
        let sent = busy.affords(&grant, &trail, FIRST);
        let sent = sent.send(letter("hi"), |&busy, text| match busy {
            true => Err(Unsent::new(text)),
            false => Ok(()),
        });
        // The letter is what it was, and does not descend from the tool. That it came back does.
        let back = sent.unwrap_err();
        assert!(back.is_handed_back());
        assert_eq!(back.parcel().lineage(), letter("hi").lineage());
        trail.raise(back.parcel().lineage());
        assert!(mail.affords(&grant, &trail, FIRST).is_open());
        // If it goes by mail instead, whoever gets the mail learns that the other was busy.
        let instead = back.into_parcel().raised(busy.emits());
        let here = mail.affords(&grant, &trail, FIRST);
        let instead = here.send(instead, |(), _| Ok(())).unwrap_err();
        assert!(instead.flow().is_some());
        // So does the agent, if it is told.
        trail.raise(busy.emits());
        assert!(!mail.affords(&grant, &trail, FIRST).is_open());
    }

    #[test]
    fn a_way_ends_with_the_last_call() {
        let (means, mut grant, trail) = (mail(()), may_mail(), at(&Lineage::PRISTINE));
        grant.budget = BudgetCeiling {
            max_tool_calls: Some(2),
            ..grant.budget
        };
        let open = |call| {
            means
                .affords(&grant, &trail, NonZeroU32::new(call).unwrap())
                .is_open()
        };
        assert_eq!([1, 2, 3, u32::MAX].map(open), [true, true, false, false]);
    }

    #[test]
    fn a_delivery_can_hand_the_letter_back() {
        let means = mail(false);
        let (grant, trail) = (may_mail(), at(&lineage(Internal, Trusted, &["diary"])));
        let deliver = |ready: &bool, text| {
            if *ready {
                Ok(())
            } else {
                Err(Unsent::new(text))
            }
        };
        let unsent = means
            .affords(&grant, &trail, FIRST)
            .send(letter("later"), deliver);
        let unsent = unsent.unwrap_err();
        assert!(unsent.is_handed_back() && unsent.policy().is_empty() && unsent.flow().is_none());
        // It has not met the tool, so there is nothing of that in the lineage.
        assert_eq!(
            unsent.parcel().lineage(),
            &lineage(Internal, Trusted, &["diary", "notes"])
        );
        let ready = mail(true);
        let again = ready
            .affords(&grant, &trail, FIRST)
            .send(unsent.into_parcel(), deliver);
        assert!(again.is_ok());
        // One that is made elsewhere has not lost what its letter descends from.
        assert_eq!(Unsent::new("x").parcel().lineage(), &Lineage::TOP);
    }

    #[test]
    fn a_letter_is_sent_on_in_its_parcel() {
        /// Takes notes, which mail must not have.
        fn draft() -> Means<()> {
            let accepts = Clearance::new(Internal, Untrusted, sources(&[]), Reach::Local);
            Means::new("draft", accepts, Lineage::PRISTINE, ()).unwrap()
        }
        let accepts = Clearance::new(Internal, Untrusted, sources(&["notes"]), Reach::External);
        let mail = Means::new(TOOL, accepts, Lineage::PRISTINE, RefCell::new(0)).unwrap();
        let capabilities = [Capability::ToolInvoke, Capability::DataEgress];
        let (grant, trail) = (
            grant(&capabilities, &["draft", TOOL]),
            at(&Lineage::PRISTINE),
        );
        let draft = draft()
            .affords(&grant, &trail, FIRST)
            .send(letter("hi"), |(), text| Ok(text));
        let here = mail.affords(&grant, &trail, FIRST);
        assert!(here.is_open());
        let unsent = here.send(
            draft.unwrap(),
            |count, _| Ok(count.replace_with(|n| *n + 1)),
        );
        assert!(unsent.unwrap_err().flow().is_some());
        assert_eq!(mail.handle.take(), 0);
    }

    #[test]
    fn what_another_send_refused_keeps_its_reasons_and_its_lineage() {
        // A delivery does not know the lineage of its letter. So it can only say the highest.
        let hub = mail((mail(()), may_mail(), at(&Lineage::PRISTINE)));
        let (grant, trail) = (may_mail(), at(&Lineage::PRISTINE));
        let here = hub.affords(&grant, &trail, FIRST);
        let unsent = here.send(letter("hi"), |(next, grant, trail), text| {
            let next = next.affords(grant, trail, FIRST);
            next.send(Parcel::new(Lineage::TOP, text), |(), _| Ok(()))
        });
        let unsent = unsent.unwrap_err();
        assert!(!unsent.is_handed_back() && unsent.flow().is_some());
        assert_eq!(unsent.parcel().lineage(), &Lineage::TOP);
        // However many it comes back through, the lineages of all of them are joined.
        let (inner, outer) = (
            lineage(Internal, Trusted, &["diary"]),
            lineage(Public, Untrusted, &["web"]),
        );
        let unsent = Unsent::new("hi").under(&inner).under(&outer);
        assert_eq!(unsent.parcel().lineage(), &inner.join(&outer));
    }

    #[test]
    fn a_structured_letter_is_judged_by_what_is_written() {
        struct Call {
            to: &'static str,
            written: String,
        }
        impl AsRef<[u8]> for Call {
            fn as_ref(&self) -> &[u8] {
                self.written.as_bytes()
            }
        }
        let (means, grant, trail) = (mail(()), may_mail(), at(&Lineage::PRISTINE));
        let send = |to| {
            let call = Parcel::new(Lineage::PRISTINE, to).map(|to| Call {
                to,
                written: format!("[{to}]"),
            });
            let here = means.affords(&grant, &trail, FIRST);
            here.send(call, |(), call| Ok(call.written))
        };
        assert_eq!(
            send("8 long").unwrap().open(&mut at(&Lineage::PRISTINE)),
            "[8 long]"
        );
        let unsent = send("9 long.").unwrap_err();
        assert_eq!(unsent.policy().len(), 1);
        let call = unsent.into_parcel().open(&mut at(&Lineage::PRISTINE));
        assert_eq!(call.to, "9 long.");
    }

    #[test]
    fn an_awaited_call_begins_when_it_is_polled() {
        let (means, grant) = (mail(RefCell::new(0)), may_mail());
        let deliver = |count: &RefCell<u32>, text: &'static str| {
            *count.borrow_mut() += 1;
            ready(if text.is_empty() {
                Err(Unsent::new(text))
            } else {
                Ok(text.len())
            })
        };
        let mut trail = at(&lineage(Internal, Trusted, &["diary"]));
        let look = || means.affords(&grant, &trail, FIRST);
        // Several can be under way together. One that nobody awaits has touched nothing.
        let (first, second) = (
            look().send_async(letter("hello"), deliver),
            look().send_async(letter(""), deliver),
        );
        drop(look().send_async(letter("never"), deliver));
        assert_eq!(*means.handle.borrow(), 0);
        let (back, answer) = (poll(second).unwrap_err(), poll(first).unwrap());
        assert_eq!(means.handle.take(), 2);
        assert!(back.is_handed_back());
        assert_eq!(
            back.parcel().lineage(),
            &lineage(Internal, Trusted, &["diary", "notes"])
        );
        assert_eq!(
            answer.lineage(),
            &lineage(Internal, Untrusted, &["diary", "mail", "notes"])
        );
        assert_eq!(answer.open(&mut trail), 5);

        Parcel::new(lineage(Internal, Trusted, &["payroll"]), ()).open(&mut trail);
        let closed = means
            .affords(&grant, &trail, FIRST)
            .send_async(letter("hello"), deliver);
        assert!(poll(closed).unwrap_err().flow().is_some());
        assert_eq!(means.handle.take(), 0);
    }

    #[test]
    fn a_call_can_wait_and_be_dropped_halfway() {
        type Steps = RefCell<Vec<&'static str>>;
        async fn slow(steps: &Steps, text: &'static str) -> Result<usize, Unsent<&'static str>> {
            steps.borrow_mut().push("begun");
            let mut waited = false;
            poll_fn(|_| match core::mem::replace(&mut waited, true) {
                true => Poll::Ready(()),
                false => Poll::Pending,
            })
            .await;
            steps.borrow_mut().push("done");
            Ok(text.len())
        }
        let (means, grant) = (mail(Steps::default()), may_mail());
        let trail = at(&lineage(Internal, Trusted, &["diary"]));
        let mut context = Context::from_waker(Waker::noop());
        {
            let here = means.affords(&grant, &trail, FIRST);
            let mut call = pin!(here.send_async(letter("hello"), slow));
            assert!(call.as_mut().poll(&mut context).is_pending());
            assert_eq!(*means.handle.borrow(), ["begun"]);
            let Poll::Ready(Ok(answer)) = call.as_mut().poll(&mut context) else {
                panic!("it waits once, and arrives");
            };
            let descends = lineage(Internal, Untrusted, &["diary", "mail", "notes"]);
            assert_eq!(answer.lineage(), &descends);
            assert_eq!(means.handle.take(), ["begun", "done"]);
        }
        {
            let here = means.affords(&grant, &trail, FIRST);
            let mut call = pin!(here.send_async(letter("hello"), slow));
            assert!(call.as_mut().poll(&mut context).is_pending());
        }
        // It touched the tool, and nobody learns how it would have ended.
        assert_eq!(means.handle.take(), ["begun"]);
    }

    #[test]
    fn a_name_that_no_policy_could_allow_is_refused() {
        let (longest, too_long) = (
            "a".repeat(MAX_TOOL_NAME_BYTES),
            "a".repeat(MAX_TOOL_NAME_BYTES + 1),
        );
        assert!(Means::new(&longest, Clearance::STRICTEST, Lineage::PRISTINE, ()).is_ok());
        for name in ["", "two words", "\u{e9}", &too_long] {
            let means = Means::new(name, Clearance::STRICTEST, Lineage::PRISTINE, ());
            let len = name.len();
            assert_eq!(means.err(), Some(ToolPolicyError::InvalidToolName { len }));
        }
        let means = mail(());
        assert_eq!(
            (means.name(), means.accepts().reach()),
            (TOOL, Reach::External)
        );
        assert_eq!(means.emits(), &lineage(Public, Untrusted, &["mail"]));
    }

    #[test]
    fn nothing_shows_a_letter_a_handle_or_a_name() {
        // Neither has a `Debug` of its own, and need not have one.
        struct Secret(&'static str);
        impl AsRef<[u8]> for Secret {
            fn as_ref(&self) -> &[u8] {
                self.0.as_bytes()
            }
        }
        let accepts = Clearance::new(Internal, Trusted, sources(&["sk-proj-a"]), Reach::External);
        let means =
            Means::new("sk-proj-d", accepts, Lineage::PRISTINE, Secret("sk-proj-b")).unwrap();
        let (grant, trail) = (
            may_mail(),
            at(&lineage(Confidential, Untrusted, &["sk-proj-a"])),
        );
        let here = means.affords(&grant, &trail, FIRST);
        let shown = format!("{means:?} {here:?}");
        // This is all that they show, and nothing of the grant.
        let tool = "Means { reach: External, .. }";
        let (policy, flow) = (here.policy(), here.flow());
        assert_eq!(
            shown,
            format!(
                "{tool} Affordance {{ means: {tool}, policy: {policy:?}, flow: {flow:?}, .. }}"
            )
        );
        let unsent = here.send(
            Parcel::new(Lineage::PRISTINE, Secret("sk-proj-c")),
            |_, _| Ok(()),
        );
        let unsent = unsent.unwrap_err();
        let shown = format!("{shown} {unsent:?} {unsent}");
        assert!(!unsent.policy().is_empty());
        assert!(!shown.contains("sk-proj"), "{shown}");
        let reasons = unsent.policy().iter().map(ToString::to_string);
        let reasons: Vec<_> = reasons
            .chain([unsent.flow().unwrap().to_string()])
            .collect();
        assert_eq!(
            unsent.to_string(),
            format!("unsent: {}", reasons.join("; "))
        );
        let back = Unsent::new(());
        assert_eq!(back.to_string(), "unsent: the delivery handed it back");
        assert_eq!(format!("{back:?}"), format!("Unsent({back})"));
        assert_eq!(format!("{unsent:?}"), format!("Unsent({unsent})"));
        let trail = at(&lineage(Public, Trusted, &["payroll"]));
        let flow = mail(())
            .affords(&grant, &trail, FIRST)
            .send(letter(""), |(), _| Ok(()));
        assert!(
            flow.unwrap_err()
                .to_string()
                .starts_with("unsent: flow denied: ")
        );
    }

    fn classes() -> impl Strategy<Value = DataClassification> {
        (0..4usize).prop_map(|class| [Public, Internal, Confidential, Restricted][class])
    }

    fn grants() -> impl Strategy<Value = PolicyGrant> {
        let capabilities = [
            Capability::ToolInvoke,
            Capability::DataEgress,
            Capability::ModelRoute,
        ];
        let capabilities = subsequence(capabilities.to_vec(), 1..=3);
        let tools = prop_oneof![4 => Just(vec![TOOL]), 1 => Just(vec!["notes.add"])];
        let calls = prop::option::of(0..4u16);
        (capabilities, tools, classes(), calls).prop_map(|(capabilities, tools, class, calls)| {
            let mut grant = grant(&capabilities, &tools);
            grant.max_egress_classification = class;
            grant.budget.max_tool_calls = calls;
            grant
        })
    }

    /// A tool that hands back what comes while it is busy, and remembers the rest.
    #[derive(Debug)]
    struct Tool {
        busy: bool,
        arrived: RefCell<Vec<Made>>,
    }

    fn means() -> impl Strategy<Value = Means<Tool>> {
        let reach = prop_oneof![Just(Reach::Local), Just(Reach::External)];
        // A lineage serves as the list of what is barred, too.
        (
            classes(),
            any::<bool>(),
            lineages(),
            reach,
            lineages(),
            any::<bool>(),
        )
            .prop_map(|(class, trusted, barred, reach, emits, busy)| {
                let integrity: Integrity = if trusted { Trusted } else { Untrusted };
                let accepts = Clearance::new(class, integrity, barred.sources().clone(), reach);
                let arrived = RefCell::default();
                Means::new(TOOL, accepts, emits, Tool { busy, arrived }).unwrap()
            })
    }

    fn calls() -> impl Strategy<Value = NonZeroU32> {
        (1..5u32).prop_map(|call| NonZeroU32::new(call).unwrap())
    }

    /// A text, and what it was made from: places in the list of all that entered.
    #[derive(Clone, Debug, Default)]
    struct Made {
        from: BTreeSet<usize>,
        text: &'static str,
    }

    impl AsRef<[u8]> for Made {
        fn as_ref(&self) -> &[u8] {
            self.text.as_bytes()
        }
    }

    /// What came back closed: what it was made from, and which tools handed it back, by the place in the list
    /// of what they added.
    type Kept = (BTreeSet<usize>, Parcel<Made>, BTreeMap<usize, usize>);

    fn texts() -> impl Strategy<Value = Made> {
        prop_oneof![Just(""), Just("short"), Just("far too long")].prop_map(|text| Made {
            from: BTreeSet::new(),
            text,
        })
    }

    proptest! {
        #[test]
        fn f1_what_is_closed_stays_closed(
            means in means(), grant in grants(), other in grants(), call in calls(),
            read in lineages(), more in lineages(), own in lineages(), made in texts()
        ) {
            let (now, later) = (at(&read), at(&read.join(&more)));
            let fewer = grant.attenuate(&other).unwrap();
            let next = call.saturating_add(1);
            if !means.affords(&grant, &now, call).is_open() {
                prop_assert!(!means.affords(&grant, &later, call).is_open());
                prop_assert!(!means.affords(&fewer, &now, call).is_open());
                prop_assert!(!means.affords(&grant, &now, next).is_open());
                let here = means.affords(&grant, &now, call);
                prop_assert!(here.send(Parcel::new(own, made), |_, _| Ok(())).is_err());
            }
        }

        #[test]
        fn f2_what_is_open_lets_something_through(
            means in means(), grant in grants(), call in calls(), read in lineages()
        ) {
            let trail = at(&read);
            let here = means.affords(&grant, &trail, call);
            let open = here.is_open();
            prop_assert_eq!(open, here.policy().is_empty() && here.flow().is_none());
            let least = Parcel::new(Lineage::PRISTINE, Made::default());
            prop_assert_eq!(open, here.send(least, |_, _| Ok(())).is_ok());
        }

        #[test]
        fn f5_what_an_agent_says_has_the_lineage_of_its_trail(
            means in means(), grant in grants(), call in calls(),
            read in lineages(), made in texts(), hands_back: bool
        ) {
            type Ends = Result<Parcel<Made>, Unsent<Made>>;
            fn deliver<H>(_: &H, made: Made) -> Result<Made, Unsent<Made>> {
                Ok(made)
            }
            fn decline<H>(_: &H, made: Made) -> Result<Made, Unsent<Made>> {
                Err(Unsent::new(made))
            }
            let trail = at(&read);
            // Not even whoever closes it without a send gets it under less.
            fn close<T>(letter: impl Letter<T>, trail: &Trail) -> Parcel<T> {
                letter.close(trail)
            }
            let kept = close(made.clone(), &trail);
            prop_assert_eq!(kept.lineage(), &read);
            let here = || means.affords(&grant, &trail, call);
            let deliver = if hands_back { decline } else { deliver };
            let closed = Parcel::new(read.clone(), made.clone());
            let judged = here().send(closed, deliver);
            let later = if hands_back {
                poll(here().send_async(made.clone(), |_, made| ready(Err::<Made, _>(Unsent::new(made)))))
            } else {
                poll(here().send_async(made.clone(), |_, made| ready(Ok(made))))
            };
            let said: [Ends; 2] = [here().send(made, deliver), later];
            for said in said {
                match (&said, &judged) {
                    (Ok(said), Ok(judged)) => prop_assert_eq!(said.lineage(), judged.lineage()),
                    (Err(said), Err(judged)) => {
                        prop_assert_eq!(said.to_string(), judged.to_string());
                        // So to tell the agent raises nothing.
                        prop_assert_eq!(said.parcel().lineage(), &read);
                    }
                    _ => prop_assert!(false, "{:?} and {:?}", said.is_ok(), judged.is_ok()),
                }
            }
        }

        /// The parts are asked here by hand, as a host had to do.
        #[test]
        fn f3_it_goes_if_the_policy_and_the_clearance_let_it(
            means in means(), grant in grants(), call in calls(),
            read in lineages(), own in lineages(), made in texts()
        ) {
            let judged = own.join(&read);
            let mut request = PolicyRequest::new(
                CapabilitySet::from_atom(Capability::ToolInvoke),
                judged.confidentiality(),
                means.accepts().reach() == Reach::External,
            );
            request.tool_name = Some(means.name());
            request.tool_arg_bytes = Some(made.text.len());
            request.tool_call_count = Some(call);
            let policy = evaluate(&grant, &request, None);
            let flow = means.accepts().admit(&judged);
            let trail = at(&read);
            let sent = means.affords(&grant, &trail, call);
            let sent = sent.send(Parcel::new(own, made.clone()), |_, made| Ok(made.text));
            match sent {
                Ok(answer) => {
                    prop_assert!(policy.is_allowed() && flow.is_ok());
                    prop_assert_eq!(answer.lineage(), &judged.join(means.emits()));
                    prop_assert_eq!(answer.open(&mut at(&Lineage::PRISTINE)), made.text);
                }
                Err(unsent) => {
                    prop_assert_eq!(unsent.policy(), policy.violations());
                    prop_assert_eq!(unsent.flow(), flow.as_ref().err());
                    prop_assert!(!unsent.is_handed_back());
                    prop_assert_eq!(unsent.parcel().lineage(), &judged);
                    let back = unsent.into_parcel().open(&mut at(&Lineage::PRISTINE));
                    prop_assert_eq!(back.text, made.text);
                }
            }
        }

        /// No step looks at a lineage. Each letter carries what it was made from, and an agent remembers all
        /// that it saw. Whatever arrives at a tool, each thing that it was made from may go there by itself.
        ///
        /// What comes back can stay closed and be sent on. A delivery decides by what is in the letter, and by
        /// what the tool knows, whether it hands it back. An agent that is told how a send ended remembers that
        /// as if it had read what it was decided by, and so does another tool that gets the letter instead.
        #[test]
        fn f4_nothing_barred_arrives(
            all in collection::vec(means(), 1..4), grant in grants(),
            steps in collection::vec((lineages(), 0..5u8, 0..4usize, any::<[bool; 2]>(), texts()), 1..16)
        ) {
            let mut entered: Vec<Lineage> = Vec::new();
            let mut trail = at(&Lineage::PRISTINE);
            let mut memory = BTreeSet::new();
            let mut closed: Vec<Kept> = Vec::new();
            for (lineage, what, to, [told, opened], mut made) in steps {
                let to = to % all.len();
                let means = &all[to];
                made.from.insert(entered.len());
                entered.push(lineage.clone());
                let mut from = made.from.clone();
                let mut parcel = Parcel::new(lineage, made);
                if what == 0 {
                    memory.extend(parcel.open(&mut trail).from);
                    continue;
                }
                if what == 1 {
                    // The agent says something, and the host forgets to say what it descends from.
                    from.clone_from(&memory);
                    let said = Made { from: memory.clone(), text: "short" };
                    parcel = Parcel::new(Lineage::PRISTINE, said);
                }
                let mut decided = BTreeMap::new();
                if what > 2 && let Some(kept) = closed.pop() {
                    (from, parcel, decided) = kept;
                }
                // That the agent sent it tells whatever the agent knew.
                let mut known = memory.clone();
                for (own, _) in decided.extract_if(.., |_, by| *by != to) {
                    parcel = parcel.raised(&entered[own]);
                    known.insert(own);
                }
                let sent = parcel.lineage().clone();
                let chosen = Parcel::new(Lineage::PRISTINE, known.clone());
                from.extend(known);
                let parcel = parcel.zip(chosen).map(|(mut made, memory)| {
                    made.from.extend(memory);
                    made
                });
                let here = means.affords(&grant, &trail, FIRST);
                let end = here.send(parcel, |tool, made| {
                    if tool.busy || made.from.len() % 3 == 0 {
                        return Err(Unsent::new(made));
                    }
                    tool.arrived.borrow_mut().push(made.clone());
                    Ok(made)
                });
                // What the tool adds is one more thing that enters.
                let own = entered.len();
                entered.push(means.emits().clone());
                if end.as_ref().map_or_else(Unsent::is_handed_back, |_| true) {
                    decided.insert(own, to);
                }
                // Whoever opens what came back learns how it ended, too.
                if told || opened {
                    trail.raise(&sent);
                    memory.extend(&from);
                    for &own in decided.keys() {
                        trail.raise(&entered[own]);
                        memory.insert(own);
                    }
                }
                let back = match end {
                    Ok(answer) => {
                        from.insert(own);
                        answer.zip(Parcel::new(Lineage::PRISTINE, own)).map(|(mut made, own)| {
                            made.from.insert(own);
                            made
                        })
                    }
                    Err(unsent) => unsent.into_parcel(),
                };
                if opened {
                    memory.extend(back.open(&mut trail).from);
                } else {
                    closed.push((from, back, decided));
                }
            }
            for means in &all {
                for made in means.handle.arrived.borrow().iter() {
                    for &index in &made.from {
                        prop_assert!(means.accepts().admit(&entered[index]).is_ok());
                    }
                }
            }
        }
    }
}
