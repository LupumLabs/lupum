//! Explicitly owned, bounded resources for composite simulations.

use crate::Forkable;
use alloc::{boxed::Box, vec::Vec};
use core::{
    any::{Any, TypeId},
    fmt,
};

/// A semantic value stored once per concrete type. Use newtypes for distinct
/// roles. Shared access must not mutate the value, even through aliases.
pub trait EnvResource: 'static {}

type Branch = fn(&dyn Any) -> Option<Box<dyn Any>>;

struct Slot {
    value: Box<dyn Any>,
    branch: Option<Branch>,
}

/// A bounded type map. Lookup is linear in the declared resource count.
/// Keys follow insertion order and are scanned without touching erased values.
pub struct EnvWorld {
    keys: Vec<TypeId>,
    slots: Vec<Slot>,
    capacity: u16,
}

impl EnvWorld {
    /// Limit the number of types. Authors bound each value's own storage.
    pub fn new(capacity: u16) -> Self {
        Self {
            keys: Vec::new(),
            slots: Vec::new(),
            capacity,
        }
    }

    /// Install a resource that cannot be implicitly copied into another lane.
    pub fn insert_resource<T: EnvResource>(&mut self, value: T) -> Result<(), WorldError> {
        self.install(value, None)
    }

    /// Opt this resource into explicit world branching.
    pub fn insert_forkable<T: EnvResource + Forkable>(
        &mut self,
        value: T,
    ) -> Result<(), WorldError> {
        self.install(
            value,
            Some(|any| {
                let fork = any.downcast_ref::<T>()?.try_fork().ok()?;
                Some(Box::new(fork))
            }),
        )
    }

    fn install<T: EnvResource>(
        &mut self,
        value: T,
        branch: Option<Branch>,
    ) -> Result<(), WorldError> {
        if self.position::<T>().is_some() {
            return Err(WorldError::Duplicate);
        }
        if self.slots.len() == usize::from(self.capacity) {
            return Err(WorldError::Full);
        }
        self.keys.try_reserve(1).map_err(|_| WorldError::Storage)?;
        self.slots.try_reserve(1).map_err(|_| WorldError::Storage)?;
        self.keys.push(TypeId::of::<T>());
        self.slots.push(Slot {
            value: Box::new(value),
            branch,
        });
        Ok(())
    }

    fn position<T: EnvResource>(&self) -> Option<usize> {
        self.keys.iter().position(|key| *key == TypeId::of::<T>())
    }

    /// Borrow one typed resource.
    pub fn get_resource<T: EnvResource>(&self) -> Option<&T> {
        self.slots[self.position::<T>()?].value.downcast_ref()
    }

    /// Mutate a resource during setup or infallible commit.
    pub fn get_resource_mut<T: EnvResource>(&mut self) -> Option<&mut T> {
        let index = self.position::<T>()?;
        self.slots[index].value.downcast_mut()
    }
}

impl Forkable for EnvWorld {
    type Error = WorldError;

    fn try_fork(&self) -> Result<Self, Self::Error> {
        if let Some(index) = self.slots.iter().position(|slot| slot.branch.is_none()) {
            return Err(WorldError::Unforkable(index));
        }
        let mut fork = Self::new(self.capacity);
        fork.keys
            .try_reserve_exact(self.keys.len())
            .map_err(|_| WorldError::Storage)?;
        fork.slots
            .try_reserve_exact(self.slots.len())
            .map_err(|_| WorldError::Storage)?;
        for (index, slot) in self.slots.iter().enumerate() {
            let branch = slot.branch.ok_or(WorldError::Unforkable(index))?;
            let value = branch(slot.value.as_ref()).ok_or(WorldError::Fork(index))?;
            fork.keys.push(self.keys[index]);
            fork.slots.push(Slot {
                value,
                branch: slot.branch,
            });
        }
        Ok(fork)
    }
}

/// A world could not be extended or branched. Indices follow insertion order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum WorldError {
    /// This type is already installed.
    Duplicate,
    /// The caller's resource ceiling was reached.
    Full,
    /// Slot storage could not be reserved.
    Storage,
    /// The resource at this slot did not opt into forking.
    Unforkable(usize),
    /// The resource at this slot refused to branch.
    Fork(usize),
}

impl fmt::Display for WorldError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Duplicate => f.write_str("duplicate resource type"),
            Self::Full => f.write_str("resource limit reached"),
            Self::Storage => f.write_str("resource storage unavailable"),
            Self::Unforkable(i) => write!(f, "resource {i} cannot branch"),
            Self::Fork(i) => write!(f, "resource {i} refused to branch"),
        }
    }
}

impl core::error::Error for WorldError {}
