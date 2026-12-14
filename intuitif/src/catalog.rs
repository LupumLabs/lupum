//! Checked finite proposal storage, bound to one immutable Intuit subject.

use intuit::{FrontierQuery, LimitKind, Limits, Refusal, Rejection};

use crate::CatalogError;

/// A caller-offered source and profile offset in independent Boolean storage.
///
/// Its position in a [`Catalog`] may identify an external action in caller
/// storage. These fields grant no authority to execute that action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Probe {
    /// Proposed source world in the catalog's observation.
    pub source: usize,
    /// Start of a complete positional atomic profile in the catalog's storage.
    pub offset: usize,
}

/// Bounds for one catalog admission, separate from selection allowances.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CatalogLimits {
    /// Maximum caller-offered entries.
    pub probes: usize,
    /// Maximum header checks, at one work unit per entry.
    pub work: usize,
}

/// A checked catalog retaining its exact observation, formula, root, and entries.
///
/// Admission validates source and profile ranges. Compatibility and
/// classical truth remain Intuit checks during selection. Borrowed entries and
/// their profiles stay immutable for the catalog's lifetime.
#[derive(Clone, Copy, Debug)]
pub struct Catalog<'r, 'm, 'f, 'c, 'v> {
    pub(crate) subject: FrontierQuery<'r, 'm, 'f>,
    pub(crate) probes: &'c [Probe],
    pub(crate) profiles: &'v [bool],
}

impl<'r, 'm, 'f, 'c, 'v> Catalog<'r, 'm, 'f, 'c, 'v> {
    /// Admit every header before any selection can run.
    ///
    /// Entry-count and whole-catalog work bounds precede scanning. Each admitted
    /// header costs one unit; no profile values or evaluation scratch are read.
    ///
    /// # Errors
    /// Refuses excessive entries, insufficient admission work, or overflowing
    /// profile ranges. With adequate resources, rejects an invalid source or
    /// out-of-bounds profile range, even if
    /// an earlier entry would yield a witness during selection.
    pub const fn new(
        subject: FrontierQuery<'r, 'm, 'f>,
        probes: &'c [Probe],
        profiles: &'v [bool],
        limits: CatalogLimits,
    ) -> Result<Self, CatalogError> {
        if probes.len() > limits.probes {
            return Err(CatalogError::ProbeLimit {
                offered: probes.len(),
                maximum: limits.probes,
            });
        }
        if probes.len() > limits.work {
            return Err(CatalogError::Refused(Refusal::Budget(LimitKind::Work)));
        }
        let model = subject.query().model();
        let worlds = model.frame().worlds();
        let atoms = model.atoms();
        match validate_headers(probes, worlds, atoms, profiles.len()) {
            Ok(()) => Ok(Self {
                subject,
                probes,
                profiles,
            }),
            Err(error) => Err(error),
        }
    }

    /// The exact universal-negation question checked by this catalog.
    #[must_use]
    pub const fn subject(self) -> FrontierQuery<'r, 'm, 'f> {
        self.subject
    }

    /// The original entries, in caller-selected policy order.
    #[must_use]
    pub const fn probes(self) -> &'c [Probe] {
        self.probes
    }

    /// Independent caller-owned storage containing every offered atom profile.
    ///
    /// Each header selects `subject.query().model().atoms()` cells at its
    /// offset. Ranges may overlap; unused storage has no logical meaning.
    #[must_use]
    pub const fn profiles(self) -> &'v [bool] {
        self.profiles
    }

    /// Header-check work performed by the successful admission call.
    #[must_use]
    pub const fn admission_work(self) -> usize {
        self.probes.len()
    }

    /// Conservative aggregate work reservation for attempting every entry.
    ///
    /// Each attempted search step reserves `check_limits.work + 1` before
    /// invoking Intuit. An empty catalog needs no reservation, even when that
    /// per-step sum would overflow. Admission work is excluded.
    ///
    /// This bounds reservations, not actual evaluator work. It does not ensure
    /// checker success, a witness, or a `NoMatch` result.
    ///
    /// # Errors
    /// Returns [`Refusal::Overflow`] if the nonempty per-step reservation or
    /// its product with the entry count cannot be represented by `usize`.
    pub const fn full_scan_reservation(self, check_limits: Limits) -> Result<usize, Refusal> {
        if self.probes.is_empty() {
            return Ok(0);
        }
        let Some(reservation) = check_limits.work.checked_add(1) else {
            return Err(Refusal::Overflow);
        };
        match reservation.checked_mul(self.probes.len()) {
            Some(work) => Ok(work),
            None => Err(Refusal::Overflow),
        }
    }
}

const fn validate_headers(
    probes: &[Probe],
    worlds: usize,
    atoms: usize,
    profiles_len: usize,
) -> Result<(), CatalogError> {
    let mut index = 0;
    while index < probes.len() {
        let probe = probes[index];
        if probe.source >= worlds {
            return Err(CatalogError::InvalidProbe {
                index,
                rejection: Rejection::World {
                    world: probe.source,
                },
            });
        }
        let Some(end) = probe.offset.checked_add(atoms) else {
            return Err(CatalogError::Refused(Refusal::Overflow));
        };
        if end > profiles_len {
            return Err(CatalogError::ProfileRange {
                index,
                offset: probe.offset,
                width: atoms,
                available: profiles_len,
            });
        }
        index += 1;
    }
    Ok(())
}
