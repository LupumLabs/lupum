//! Map input into a solver's vocabulary before dispatch.

use super::{Action, CompareMode, SceneError, ViewportControl, ViewportScene, fields};
use super::{MAX_CONTROLS, MAX_OPTIONS};
use alloc::boxed::Box;

/// A bounded timeline command. Saved timestamps come from an admitted frame.
#[derive(Clone, Copy, Debug, PartialEq)]
#[non_exhaustive]
pub enum Playback {
    /// Begin advancing the simulation.
    Play,
    /// Stop advancing it.
    Pause,
    /// Advance one step.
    Step,
    /// Move to a zero-based playback frame.
    Seek(u32),
    /// Select a recorded sample.
    Saved {
        /// Ordinal in the saved time list.
        index: u32,
        /// Exact saved time in seconds.
        seconds: f64,
    },
}

/// A host-approved mapping for one control. The same declaration works
/// without a renderer. The environment must still validate its own actions.
///
/// ```
/// use lupum::viewport::{Action, ControlBinding, SceneError};
///
/// #[derive(Debug, PartialEq)]
/// enum Command { Power(f64) }
///
/// let power = ControlBinding::Parameter {
///     name: "burner_power",
///     unit: "1/s",
///     range: [0.0, 2.0],
///     map: Box::new(Command::Power),
/// };
/// assert_eq!(power.resolve(Action::Parameter(1.5)), Ok(Command::Power(1.5)));
/// assert_eq!(power.resolve(Action::Parameter(f64::NAN)), Err(SceneError::Control));
/// ```
///
/// For a viewer, grant [`super::ViewportPolicy::allow_controls`] and use
/// [`ViewportScene::bind`] to require the admitted descriptor. A host must
/// check the displayed revision before dispatch.
#[non_exhaustive]
pub enum ControlBinding<A> {
    /// A named physical parameter in the declared units.
    Parameter {
        /// Match this exact descriptor, even if control ordering changes.
        name: &'static str,
        /// No implicit unit conversion.
        unit: &'static str,
        /// Inclusive bounds independent of the current display.
        range: [f64; 2],
        /// Construct the typed action after validation.
        map: Box<dyn Fn(f64) -> A + Send + Sync>,
    },
    /// A choice with a host-owned ordinal mapping.
    Choice {
        /// Exact control name.
        name: &'static str,
        /// Maximum displayed count authorized by the host.
        max_options: u32,
        /// Reject unsupported ordinals with `None`.
        map: Box<dyn Fn(u32) -> Option<A> + Send + Sync>,
    },
    /// Bounded playback. A solver can accept just the commands it supports.
    Timeline {
        /// Upper bound on the number of addressable frames.
        frames: u32,
        /// Return None for unsupported commands.
        map: Box<dyn Fn(Playback) -> Option<A> + Send + Sync>,
    },
    /// Reconfigure a particular comparison layer.
    Comparison {
        /// Expected zero-based layer index.
        layer: u8,
        /// Map the comparison mode to the solver's action.
        map: Box<dyn Fn(CompareMode) -> A + Send + Sync>,
    },
}

impl<A> ControlBinding<A> {
    /// Resolve a headless action. Saved timestamps require a displayed frame.
    pub fn resolve(&self, action: Action) -> Result<A, SceneError> {
        self.map(action, &[])
    }

    fn map(&self, action: Action, saved: &[f64]) -> Result<A, SceneError> {
        match (self, action) {
            (
                Self::Parameter {
                    name,
                    unit,
                    range: [lo, hi],
                    map,
                },
                Action::Parameter(value),
            ) => {
                fields::label(name, 48)?;
                fields::label(unit, 24)?;
                if lo >= hi || !(hi - lo).is_finite() || !(*lo..=*hi).contains(&value) {
                    return Err(SceneError::Control);
                }
                Ok(map(value))
            }
            (
                Self::Choice {
                    name,
                    max_options,
                    map,
                },
                Action::Choice(index),
            ) if *max_options <= MAX_OPTIONS && index < *max_options => {
                fields::label(name, 48)?;
                map(index).ok_or(SceneError::Control)
            }
            (Self::Timeline { frames, map }, request) if (1..=MAX_OPTIONS).contains(frames) => {
                let recorded = |index: u32| {
                    let seconds = *saved.get(index as usize)?;
                    (index < *frames).then_some(Playback::Saved { index, seconds })
                };
                let command = match request {
                    Action::Play => Playback::Play,
                    Action::Pause => Playback::Pause,
                    Action::Step => Playback::Step,
                    Action::Seek(index) if index < *frames => Playback::Seek(index),
                    Action::SavedFrame(index) => recorded(index).ok_or(SceneError::Control)?,
                    Action::SavedTime(time) => {
                        let index = saved
                            .iter()
                            .position(|t| *t == time)
                            .ok_or(SceneError::Control)?;
                        recorded(index as u32).ok_or(SceneError::Control)?
                    }
                    _ => return Err(SceneError::Control),
                };
                map(command).ok_or(SceneError::Control)
            }
            (Self::Comparison { layer, map }, Action::Compare(mode))
                if usize::from(*layer) < super::MAX_LAYERS =>
            {
                Ok(map(mode))
            }
            _ => Err(SceneError::Control),
        }
    }
}

impl ViewportScene {
    /// Require both the admitted descriptor and the independently approved
    /// binding to authorize the action. Hosts additionally pin the revision.
    pub fn bind<A>(
        &self,
        control: u8,
        action: Action,
        binding: &ControlBinding<A>,
    ) -> Result<A, SceneError> {
        self.interaction(control, action)?;
        let descriptor = &self.frame().controls[usize::from(control)];
        match (descriptor, binding) {
            (
                ViewportControl::Parameter { name, unit, .. },
                ControlBinding::Parameter {
                    name: expected,
                    unit: units,
                    ..
                },
            ) if name.as_ref() == *expected && unit.as_ref() == *units => binding.resolve(action),
            (
                ViewportControl::Choice { name, options, .. },
                ControlBinding::Choice {
                    name: expected,
                    max_options,
                    ..
                },
            ) if name.as_ref() == *expected && options <= max_options => binding.resolve(action),
            (ViewportControl::Timeline { saved_times, .. }, ControlBinding::Timeline { .. }) => {
                binding.map(action, saved_times)
            }
            (ViewportControl::Comparison(id), ControlBinding::Comparison { layer, .. })
                if id == layer =>
            {
                binding.resolve(action)
            }
            _ => Err(SceneError::Control),
        }
    }
}

/// Host-owned bindings in control index order. Entries are installed once,
/// so dispatch can borrow captured configuration without cloning it.
pub struct ControlBindings<A> {
    view: super::ViewId,
    slots: [Option<ControlBinding<A>>; MAX_CONTROLS],
}

impl<A> Default for ControlBindings<A> {
    fn default() -> Self {
        Self::for_view(super::ViewId::DEFAULT)
    }
}

impl<A> ControlBindings<A> {
    /// Restrict event dispatch to this extractor.
    pub fn for_view(view: super::ViewId) -> Self {
        Self {
            view,
            slots: [const { None }; MAX_CONTROLS],
        }
    }

    /// Only controls staged by this view can use the bindings.
    pub fn view(&self) -> super::ViewId {
        self.view
    }

    /// Install a binding without replacing an existing grant.
    pub fn insert(&mut self, index: u8, binding: ControlBinding<A>) -> Result<(), SceneError> {
        let slot = self
            .slots
            .get_mut(usize::from(index))
            .ok_or(SceneError::Control)?;
        if slot.is_some() {
            return Err(SceneError::Control);
        }
        *slot = Some(binding);
        Ok(())
    }

    /// After checking the revision, supply the view ID that produced the
    /// admitted scene. Never take this ID from the renderer event.
    pub fn bind(
        &self,
        displayed: super::ViewId,
        scene: &ViewportScene,
        index: u8,
        action: Action,
    ) -> Result<A, SceneError> {
        if displayed != self.view {
            return Err(SceneError::Control);
        }
        let grant = self
            .slots
            .get(usize::from(index))
            .and_then(Option::as_ref)
            .ok_or(SceneError::Control)?;
        scene.bind(index, action, grant)
    }
}
