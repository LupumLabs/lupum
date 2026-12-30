//! Several writes that stand together or not at all.

use crate::board::Board;
use crate::id::MessageId;
use crate::limits::Refusal;
use crate::name::{Address, Label};
use crate::record::{Draft, Subject};
use crate::station::{Sent, Station};

/// Several writes of a [`Station`] that stand together or not at all. [`Station::batch`] begins one.
///
/// They are made on a copy, and [`commit`](Self::commit) puts that in place of the station. If the batch
/// is dropped instead, by an early return or a panic, the station is as it was before. A refused write
/// changes nothing in the batch, so the others can still be committed.
///
/// ```
/// use fora::{Draft, MessageId, Refusal, Sent, Station};
///
/// /// Puts a message in place of another. If it does not fit, the old one stays.
/// fn replace(station: &mut Station, now: u64, old: MessageId, new: Draft) -> Result<Sent, Refusal> {
///     let mut batch = station.batch();
///     batch.retire([old])?;
///     let sent = batch.send(now, new)?;
///     batch.commit();
///     Ok(sent)
/// }
/// ```
///
/// What is committed goes to disk in one save, with whatever else is unsaved. Peers hear of it as of any
/// news, in frames that can arrive apart.
///
/// Nothing of a batch can be saved, or leave, before it is committed. It has no
/// [`save`](Station::save), [`snapshot`](Station::snapshot) or [`saved`](Station::saved):
///
/// ```compile_fail,E0599
/// fn too_soon(station: &mut fora::Station) {
///     let mut batch = station.batch();
///     let _ = batch.snapshot();
/// }
/// ```
///
/// And while it is open, its station can do nothing else:
///
/// ```compile_fail,E0499
/// fn meanwhile(station: &mut fora::Station) {
///     let batch = station.batch();
///     let _ = station.snapshot();
///     batch.commit();
/// }
/// ```
#[derive(Debug)]
#[must_use = "a batch that is dropped changes nothing, so `commit` it"]
pub struct Batch<'a> {
    station: &'a mut Station,
    next: Station,
}

impl<'a> Batch<'a> {
    pub(crate) fn new(station: &'a mut Station) -> Self {
        let next = station.copy();
        Self { station, next }
    }

    /// The board as the writes so far leave it.
    #[must_use]
    pub const fn board(&self) -> &Board {
        self.next.board()
    }

    /// Makes every write of this batch stand.
    pub fn commit(self) {
        *self.station = self.next;
    }

    /// As [`Station::send`]. If the batch is dropped, the identity goes to a later write, so show the
    /// receipt to nobody before the batch is committed and saved.
    pub fn send(&mut self, now: u64, draft: Draft) -> Result<Sent, Refusal> {
        self.next.send(now, draft)
    }

    /// As [`Station::supersede`]. If the batch is dropped, `prior` stays live and the new identity
    /// goes to a later write.
    pub fn supersede(
        &mut self,
        now: u64,
        prior: MessageId,
        replacement: Draft,
    ) -> Result<Sent, Refusal> {
        self.next.supersede(now, prior, replacement)
    }

    /// As [`Station::retire`].
    pub fn retire(&mut self, ids: impl IntoIterator<Item = MessageId>) -> Result<(), Refusal> {
        self.next.retire(ids)
    }

    /// As [`Station::label`].
    pub fn label(
        &mut self,
        owner: &Address,
        subject: &Subject,
        label: &Label,
    ) -> Result<(), Refusal> {
        self.next.label(owner, subject, label)
    }

    /// As [`Station::unlabel`].
    pub fn unlabel(
        &mut self,
        owner: &Address,
        subject: &Subject,
        label: &Label,
    ) -> Result<(), Refusal> {
        self.next.unlabel(owner, subject, label)
    }

    /// As [`Station::mark_read`].
    pub fn mark_read(
        &mut self,
        reader: &Address,
        mailbox: &Address,
        ids: impl IntoIterator<Item = MessageId>,
    ) -> Result<(), Refusal> {
        self.next.mark_read(reader, mailbox, ids)
    }

    /// As [`Station::mark_all_read`].
    pub fn mark_all_read(&mut self, reader: &Address, mailbox: &Address) -> Result<(), Refusal> {
        self.next.mark_all_read(reader, mailbox)
    }

    /// As [`Station::forget_read`].
    pub fn forget_read(&mut self, reader: &Address, mailbox: &Address) -> Result<(), Refusal> {
        self.next.forget_read(reader, mailbox)
    }

    /// As [`Station::sweep`].
    pub fn sweep(
        &mut self,
        retire_label: impl FnMut(&Board, &Address, &Subject, &Label) -> bool,
        retire_read: impl FnMut(&Board, &Address, &Address) -> bool,
    ) -> Result<usize, Refusal> {
        self.next.sweep(retire_label, retire_read)
    }
}
