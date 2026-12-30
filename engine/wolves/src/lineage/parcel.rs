//! Values that keep their lineage until somebody opens them.

use core::fmt;

use super::{Lineage, Trail};

/// A value, and its lineage, which is what it descends from.
///
/// [`Self::open`] gives the value, and raises a trail to the lineage first. So nobody has to keep the two
/// together by hand, also while the value is worked on, joined with another, or passed on.
///
/// Apart from that, only the work of [`Self::map`] and a delivery of [`affordance`](crate::affordance) get to
/// see the value. They are the host's own code, and the compiler sees to it that they capture nothing, but not
/// that they show nothing. So a parcel stops a mistake, and not a host that means to cheat.
///
/// ```
/// use wolves::lineage::{Integrity, Lineage, Parcel, SourceName, Sources, Trail};
/// use wolves::policy::DataClassification;
///
/// // A tool that returns a page says where it comes from.
/// let web = Sources::from(SourceName::new("web").unwrap());
/// let lineage = Lineage::new(DataClassification::Public, Integrity::Untrusted, web);
/// let page = Parcel::new(lineage.clone(), "one two three");
///
/// // Work on it shows it to nobody. To open it is to have read it.
/// let words = page.map(|text| text.split(' ').count());
/// let mut trail = Trail::new(Lineage::PRISTINE);
/// assert_eq!(words.open(&mut trail), 3);
/// assert_eq!(trail.current(), &lineage);
/// ```
///
/// What an agent says after that descends from all that it has read. It needs no parcel to go to a tool, because
/// [`send`](crate::affordance::Affordance::send) joins in the lineage of the trail.
///
/// It promises that the two stay together, and it promises no secrecy. The value is plain in memory, so whoever can
/// read that, or a page of it that was swapped to disk, can read the value. It has no serialized form, because there
/// nothing would keep the two together.
///
/// Put in a value that nobody else can change. If `T` shares something, as an `Rc<RefCell<_>>` does, a clone
/// of the parcel shares it too, and what is written through one shows in the other, with a lineage that knows
/// nothing of it.
///
/// The lineage is there for anybody to see. If what a scanner found in the value [raised](Self::raised) it, the
/// lineage tells that much about the value.
///
/// The value cannot be taken out, nor used in the place of one without a lineage, nor compared with a guess:
///
/// ```compile_fail,E0616
/// fn show(page: wolves::lineage::Parcel<String>) -> String {
///     page.value
/// }
/// ```
/// ```compile_fail,E0308
/// fn show(page: wolves::lineage::Parcel<String>) -> String {
///     page
/// }
/// ```
/// ```compile_fail,E0308
/// fn show(page: wolves::lineage::Parcel<String>) -> Option<String> {
///     let mut shown = None;
///     page.map(|text| shown = Some(text));
///     shown
/// }
/// ```
/// ```compile_fail,E0369
/// fn guessed(page: wolves::lineage::Parcel<String>, guess: wolves::lineage::Parcel<String>) -> bool {
///     page == guess
/// }
/// ```
#[derive(Clone)]
pub struct Parcel<T> {
    lineage: Lineage,
    value: T,
}

impl<T> Parcel<T> {
    /// Keeps `value` together with its `lineage`.
    ///
    /// This is for a value that comes from elsewhere, such as a page that was fetched, and the host says what it
    /// descends from. What an agent hands to another has the lineage of its trail, and so has its choice of a
    /// parcel to hand on.
    pub const fn new(lineage: Lineage, value: T) -> Self {
        Self { lineage, value }
    }

    /// Returns the lineage.
    pub const fn lineage(&self) -> &Lineage {
        &self.lineage
    }

    /// Returns the value, after `trail` has risen to its lineage. Nothing else returns it.
    ///
    /// `trail` is that of whoever gets to see the value. A new one would forget what they had read before.
    pub fn open(self, trail: &mut Trail) -> T {
        trail.raise(&self.lineage);
        self.value
    }

    /// Works on the value and keeps the lineage.
    ///
    /// `f` sees the value, and no trail rises. So it must not show the value to anybody, nor by a panic:
    /// `Result::unwrap` prints the error, which may quote it. Work that can fail returns its [`Result`], which
    /// then stays in the parcel:
    ///
    /// ```
    /// use wolves::lineage::{Lineage, Parcel};
    ///
    /// let number = Parcel::new(Lineage::TOP, "not a number").map(str::parse::<u8>);
    /// assert_eq!(number.lineage(), &Lineage::TOP);
    /// ```
    ///
    /// `f` is a function or a closure that captures nothing. So it works on this value alone, and what else
    /// it needs comes in with a lineage of its own, by [`Self::zip`]:
    ///
    /// ```
    /// use wolves::lineage::{Lineage, Parcel};
    ///
    /// let limit = 3;
    /// let text = Parcel::new(Lineage::TOP, "a page");
    /// let cut = text.zip(Parcel::new(Lineage::PRISTINE, limit)).map(|(text, limit)| &text[..limit]);
    /// assert_eq!(cut.lineage(), &Lineage::TOP);
    /// ```
    #[must_use]
    pub fn map<U>(self, f: fn(T) -> U) -> Parcel<U> {
        Parcel::new(self.lineage, f(self.value))
    }

    /// Joins `by` into the lineage.
    #[must_use]
    pub fn raised(self, by: &Lineage) -> Self {
        Self::new(self.lineage.join(by), self.value)
    }

    /// Puts two values into one parcel, with the join of their lineages.
    #[must_use]
    pub fn zip<U>(self, other: Parcel<U>) -> Parcel<(T, U)> {
        Parcel::new(self.lineage.join(&other.lineage), (self.value, other.value))
    }
}

/// Shows the levels of the lineage and how many sources it has. A peer may have chosen their names.
impl<T> fmt::Debug for Parcel<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (level, trust) = (self.lineage.confidentiality(), self.lineage.integrity());
        write!(f, "Parcel({}, {}, ", level.as_str(), trust.as_str())?;
        match self.lineage.sources().names() {
            Some(names) => write!(f, "{} source(s))", names.len()),
            None => f.write_str("every source)"),
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::{collections::BTreeSet, format, string::String, vec, vec::Vec};

    use proptest::{collection, prelude::*};

    use super::*;
    use crate::{
        capability::{
            DataClassification::{Confidential, Internal, Public},
            PolicyGrant, PrincipalId,
        },
        lineage::{
            Clearance,
            Integrity::{Trusted, Untrusted},
            tests::{lineage, lineages},
        },
        relay::{Bounds, Relay},
        scope::ScopeSet,
    };

    #[test]
    fn a_parcel_shows_neither_its_value_nor_its_sources() {
        // It has no `Debug` of its own, and need not have one.
        struct Secret(&'static str);
        let read = lineage(Confidential, Untrusted, &["sk-proj-a", "sk-proj-b"]);
        let parcel = Parcel::new(read, Secret("sk-proj-c"));
        assert_eq!(
            format!("{parcel:?} {parcel:#?}"),
            "Parcel(confidential, untrusted, 2 source(s)) Parcel(confidential, untrusted, 2 source(s))"
        );
        let every = Parcel::new(Lineage::TOP, ());
        assert_eq!(
            format!("{every:?}"),
            "Parcel(restricted, untrusted, every source)"
        );
        let mut trail = Trail::new(Lineage::PRISTINE);
        assert_eq!(parcel.open(&mut trail).0, "sk-proj-c");
    }

    #[test]
    fn work_on_a_parcel_keeps_every_lineage_that_went_in() {
        let mail = Parcel::new(lineage(Confidential, Trusted, &["mail"]), "hello");
        let page = Parcel::new(lineage(Public, Untrusted, &["web"]), 2);
        let both = mail
            .clone()
            .zip(page)
            .map(|(text, times)| text.repeat(times));
        assert_eq!(
            both.lineage(),
            &lineage(Confidential, Untrusted, &["mail", "web"])
        );
        let raised = mail.raised(&lineage(Internal, Untrusted, &["scan"]));
        assert_eq!(
            raised.lineage(),
            &lineage(Confidential, Untrusted, &["mail", "scan"])
        );

        // To open one is to have read it, and to drop one is not.
        let mut trail = Trail::new(lineage(Public, Trusted, &["notes"]));
        drop(raised);
        assert_eq!(trail.current(), &lineage(Public, Trusted, &["notes"]));
        let text: String = both.open(&mut trail);
        assert_eq!(text, "hellohello");
        let read = lineage(Confidential, Untrusted, &["mail", "notes", "web"]);
        assert_eq!(trail.current(), &read);
    }

    #[test]
    fn a_delegate_starts_from_what_was_opened() {
        let bounds = |who: &str| {
            let grant = PolicyGrant::deny_all(PrincipalId::new(who).unwrap());
            Bounds::new(
                grant,
                ScopeSet::EMPTY,
                Clearance::STRICTEST,
                Lineage::PRISTINE,
            )
            .unwrap()
        };
        let mut trail = Trail::new(Lineage::PRISTINE);
        Parcel::new(lineage(Confidential, Untrusted, &["mail", "web"]), ()).open(&mut trail);
        let worker = Relay::root(bounds("lead")).delegate(&trail, &bounds("worker"));
        assert_eq!(worker.unwrap().start_trail(), trail);
    }

    /// What happens between agents, each of whom is a number.
    #[derive(Clone, Debug)]
    enum Step {
        /// Something new enters from outside.
        Enter(Lineage),
        Open(usize),
        Say(usize),
        /// One agent hands another a parcel that it did not open.
        Hand(usize, usize),
        /// One agent tells a new one what to do.
        Instruct(usize),
        /// A scanner looks at the value, and finds something.
        Scan(Lineage),
        Zip,
        Copy,
    }

    fn arb_steps() -> impl Strategy<Value = Vec<Step>> {
        let agent = || 0..4usize;
        let step = prop_oneof![
            4 => lineages().prop_map(Step::Enter),
            3 => agent().prop_map(Step::Open),
            2 => agent().prop_map(Step::Say),
            2 => (agent(), agent()).prop_map(|(from, to)| Step::Hand(from, to)),
            1 => agent().prop_map(Step::Instruct),
            1 => lineages().prop_map(Step::Scan),
            2 => Just(Step::Zip),
            1 => Just(Step::Copy),
        ];
        collection::vec(step, 0..24)
    }

    /// What a value was made from, or what an agent remembers: places in the list of all that entered.
    type Descent = BTreeSet<usize>;

    proptest! {
        #[test]
        fn p1_a_trail_rises_by_exactly_the_lineage_that_it_opens(
            start in lineages(), opened in collection::vec(lineages(), 0..5)
        ) {
            let mut trail = Trail::new(start.clone());
            let mut read = start;
            for lineage in opened {
                prop_assert_eq!(Parcel::new(lineage.clone(), 7).open(&mut trail), 7);
                read = read.join(&lineage);
                prop_assert_eq!(trail.current(), &read);
                prop_assert!(lineage.flows_to(trail.current()));
            }
        }

        #[test]
        fn p2_work_on_a_parcel_never_lowers_a_lineage(a in lineages(), b in lineages()) {
            let parcel = || Parcel::new(a.clone(), 1);
            let (mapped, raised) = (parcel().map(|one| one + 1), parcel().raised(&b));
            let zipped = parcel().zip(Parcel::new(b.clone(), 2));
            prop_assert_eq!(mapped.lineage(), &a);
            prop_assert_eq!(raised.lineage(), &a.join(&b));
            prop_assert_eq!(zipped.lineage(), &a.join(&b));
        }

        /// No step looks at a lineage. Each value carries what it was made from, and each agent remembers
        /// all that it saw and says all that it remembers. The lineages have to say the same.
        #[test]
        fn p3_a_lineage_is_that_of_all_that_went_in(steps in arb_steps()) {
            let mut entered = Vec::new();
            let mut held: Vec<Parcel<Descent>> = Vec::new();
            let mut agents = vec![(Trail::new(Lineage::PRISTINE), Descent::new())];
            for step in steps {
                let many = agents.len();
                match step {
                    Step::Enter(lineage) => {
                        held.push(Parcel::new(lineage.clone(), [entered.len()].into()));
                        entered.push(lineage);
                    }
                    Step::Open(agent) => if let Some(value) = held.pop() {
                        let (trail, memory) = &mut agents[agent % many];
                        memory.extend(value.open(trail));
                    },
                    Step::Say(agent) => {
                        let (trail, memory) = &agents[agent % many];
                        held.push(Parcel::new(trail.current().clone(), memory.clone()));
                    }
                    Step::Hand(giver, taker) => if let Some(value) = held.pop() {
                        let (trail, memory) = &agents[giver % many];
                        // That it was this one tells whatever the giver knew.
                        let handed = Parcel::new(trail.current().clone(), value);
                        let told = memory.clone();
                        let (trail, memory) = &mut agents[taker % many];
                        held.push(handed.open(trail));
                        memory.extend(told);
                    },
                    Step::Instruct(agent) => if many < 4 {
                        let (trail, memory) = &agents[agent % many];
                        let next = (Trail::new(trail.current().clone()), memory.clone());
                        agents.push(next);
                    },
                    Step::Scan(found) => if let Some(value) = held.pop() {
                        let report = Parcel::new(found.clone(), entered.len());
                        held.push(value.zip(report).map(|(mut made, index)| {
                            made.insert(index);
                            made
                        }));
                        entered.push(found);
                    },
                    Step::Zip => if held.len() > 1 {
                        let (last, first) = (held.pop().unwrap(), held.pop().unwrap());
                        held.push(first.zip(last).map(|(first, last)| &first | &last));
                    },
                    Step::Copy => held.extend(held.last().cloned()),
                }
            }
            let of = |made: &Descent| {
                let lineages = made.iter().map(|&index| &entered[index]);
                lineages.fold(Lineage::PRISTINE, |all, lineage| all.join(lineage))
            };
            for (trail, memory) in &agents {
                prop_assert_eq!(trail.current(), &of(memory));
            }
            for value in held {
                let lineage = value.lineage().clone();
                let mut trail = Trail::new(Lineage::PRISTINE);
                prop_assert_eq!(&lineage, &of(&value.open(&mut trail)));
                prop_assert_eq!(trail.current(), &lineage);
            }
        }
    }
}
