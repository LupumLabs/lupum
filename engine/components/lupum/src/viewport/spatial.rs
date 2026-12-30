//! Data-only spatial vocabulary for a host renderer.

use super::SceneError;

/// Two Cartesian components.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Vec2 {
    /// X coordinate.
    pub x: f32,
    /// Y coordinate.
    pub y: f32,
}

impl Vec2 {
    /// Construct a planar vector.
    pub const fn new(x: f32, y: f32) -> Self {
        Self { x, y }
    }
}

/// Three Cartesian components.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Vec3 {
    /// X coordinate.
    pub x: f32,
    /// Y coordinate.
    pub y: f32,
    /// Z coordinate.
    pub z: f32,
}

impl Vec3 {
    /// Origin.
    pub const ZERO: Self = Self::new(0.0, 0.0, 0.0);
    /// Unit scale on every axis.
    pub const ONE: Self = Self::new(1.0, 1.0, 1.0);

    /// Construct a spatial vector.
    pub const fn new(x: f32, y: f32, z: f32) -> Self {
        Self { x, y, z }
    }

    /// Components in buffer order.
    pub const fn to_array(self) -> [f32; 3] {
        [self.x, self.y, self.z]
    }
}

/// Rotation with vector part xyz followed by scalar part w.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Quat {
    /// X component.
    pub x: f32,
    /// Y component.
    pub y: f32,
    /// Z component.
    pub z: f32,
    /// Scalar component.
    pub w: f32,
}

impl Quat {
    /// No rotation.
    pub const IDENTITY: Self = Self::from_xyzw(0.0, 0.0, 0.0, 1.0);

    /// The host checks unit length at admission.
    pub const fn from_xyzw(x: f32, y: f32, z: f32, w: f32) -> Self {
        Self { x, y, z, w }
    }
}

/// Signed local scale, then rotation, then translation.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Transform {
    /// Translation in metres.
    pub translation: Vec3,
    /// Unit quaternion.
    pub rotation: Quat,
    /// Nonzero local scale factors.
    pub scale: Vec3,
}

impl Transform {
    /// Identity transform.
    pub const IDENTITY: Self = Self {
        translation: Vec3::ZERO,
        rotation: Quat::IDENTITY,
        scale: Vec3::ONE,
    };

    /// Pure translation.
    pub const fn from_xyz(x: f32, y: f32, z: f32) -> Self {
        Self {
            translation: Vec3::new(x, y, z),
            ..Self::IDENTITY
        }
    }

    fn valid(self) -> bool {
        let Quat { x, y, z, w } = self.rotation;
        let norm = [x, y, z, w]
            .map(f64::from)
            .iter()
            .map(|v| v * v)
            .sum::<f64>();
        (norm - 1.0).abs() <= 1e-5
            && self.translation.to_array().into_iter().all(f32::is_finite)
            && self
                .scale
                .to_array()
                .into_iter()
                .all(|s| s.is_finite() && s.recip().is_finite())
    }
}

impl Default for Transform {
    fn default() -> Self {
        Self::IDENTITY
    }
}

/// Linear-light RGBA components.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct LinearRgba {
    /// Red.
    pub red: f32,
    /// Green.
    pub green: f32,
    /// Blue.
    pub blue: f32,
    /// Opacity.
    pub alpha: f32,
}

/// Gamma-encoded sRGB with linear alpha.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Srgba {
    /// Red.
    pub red: f32,
    /// Green.
    pub green: f32,
    /// Blue.
    pub blue: f32,
    /// Opacity.
    pub alpha: f32,
}

/// Color space is explicit. This profile uses normalized components.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Color {
    /// Linear RGB.
    LinearRgba(LinearRgba),
    /// Standard RGB.
    Srgba(Srgba),
}

impl Color {
    /// Construct a linear color.
    pub const fn linear_rgba(red: f32, green: f32, blue: f32, alpha: f32) -> Self {
        Self::LinearRgba(LinearRgba {
            red,
            green,
            blue,
            alpha,
        })
    }

    /// Construct an sRGB color.
    pub const fn srgba(red: f32, green: f32, blue: f32, alpha: f32) -> Self {
        Self::Srgba(Srgba {
            red,
            green,
            blue,
            alpha,
        })
    }

    pub(super) fn valid(self) -> bool {
        let values = match self {
            Self::LinearRgba(c) => [c.red, c.green, c.blue, c.alpha],
            Self::Srgba(c) => [c.red, c.green, c.blue, c.alpha],
        };
        values.iter().all(|x| (0.0..=1.0).contains(x))
    }
}

/// Visibility is a presentation hint. Hidden geometry still incurs full validation.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Visibility {
    /// Follow the host's parent visibility.
    #[default]
    Inherited,
    /// Request visibility.
    Visible,
    /// Suppress drawing.
    Hidden,
}

/// Perspective camera parameters.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PerspectiveProjection {
    /// Vertical field of view in radians.
    pub fov: f32,
    /// Positive width divided by height.
    pub aspect_ratio: f32,
    /// Positive near-plane distance.
    pub near: f32,
    /// Far-plane distance greater than near.
    pub far: f32,
}

/// Orthographic camera parameters.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct OrthographicProjection {
    /// Positive view scale.
    pub scale: f32,
    /// Near-plane offset.
    pub near: f32,
    /// Far-plane offset greater than near.
    pub far: f32,
}

/// Closed camera projections.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Projection {
    /// Perspective view.
    Perspective(PerspectiveProjection),
    /// Parallel view.
    Orthographic(OrthographicProjection),
}

impl Projection {
    fn valid(self) -> bool {
        let positive = |v: f32| v.is_finite() && v > 0.0 && v.recip().is_finite();
        match self {
            Self::Perspective(p) => {
                positive(p.fov)
                    && p.fov < core::f32::consts::PI
                    && positive(p.aspect_ratio)
                    && positive(p.near)
                    && positive(p.far - p.near)
            }
            Self::Orthographic(p) => positive(p.scale) && positive(p.far - p.near),
        }
    }
}

/// A pose and lens shared by both lanes.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Camera3d {
    /// Camera transform.
    pub transform: Transform,
    /// Bounded lens parameters.
    pub projection: Projection,
}

/// Spatial presentation shared by every layer in a frame.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Spatial {
    /// Pose of the shared mesh.
    pub transform: Transform,
    /// Initial drawing preference.
    pub visibility: Visibility,
    /// Optional initial camera. The host supplies a default when omitted.
    pub camera: Option<Camera3d>,
    /// Optional background color.
    pub clear_color: Option<Color>,
}

impl Spatial {
    pub(super) fn validate(self) -> Result<(), SceneError> {
        if self.transform.valid()
            && self.clear_color.is_none_or(Color::valid)
            && self
                .camera
                .is_none_or(|camera| camera.transform.valid() && camera.projection.valid())
        {
            Ok(())
        } else {
            Err(SceneError::Spatial)
        }
    }
}
