//! Screen-space data. The host owns shaders and independent telemetry evidence.

use super::{SceneError, TelemetryValue, fields::label};
use alloc::boxed::Box;
use core::fmt;

/// A directly measured value. No conversion through a display field or
/// multiplication by a display scale is required.
#[derive(Clone, PartialEq, Eq)]
pub struct Telemetry {
    /// Lane number in a grouped frame, or `None` for a shared measurement.
    pub lane: Option<u8>,
    /// Unique field or telemetry name, up to 48 ASCII bytes.
    pub name: Box<str>,
    /// Physical unit or `1` for dimensionless values, up to 24 ASCII bytes.
    pub unit: Box<str>,
    /// Value to check against the trusted measurement.
    pub value: TelemetryValue,
}

impl fmt::Debug for Telemetry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Telemetry").finish_non_exhaustive()
    }
}

impl Telemetry {
    pub(super) fn validate(&self) -> Result<(), SceneError> {
        label(&self.name, 48)?;
        label(&self.unit, 24)?;
        if matches!(self.value, TelemetryValue::F64(n) if !n.is_finite()) {
            return Err(SceneError::Domain);
        }
        Ok(())
    }

    pub(super) fn value_bytes(&self) -> u64 {
        // One discriminant followed by the exact scalar.
        1 + if matches!(self.value, TelemetryValue::Bool(_)) {
            1
        } else {
            8
        }
    }
}

/// Physical or rendering meaning of a mask channel. Any opacity-premultiplied
/// weighting between channels is a publisher and host convention.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum MaskChannel {
    /// Coverage.
    Opacity,
    /// Unsigned signal level.
    Intensity,
    /// Signed field.
    Signed,
    /// Thermal color coordinate.
    Thermal,
    /// Fine structure emphasis.
    Ridges,
    /// Projected moment.
    Moment,
    /// Normalized depth.
    Depth,
}

/// Tightly packed channel order, independent of a device texture format.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum MaskFormat {
    /// One byte per texel.
    R8(MaskChannel),
    /// Four bytes with distinct meanings in RGBA order.
    Rgba8([MaskChannel; 4]),
}

impl MaskFormat {
    /// Channel order within each texel.
    pub fn channels(&self) -> &[MaskChannel] {
        match self {
            Self::R8(channel) => core::slice::from_ref(channel),
            Self::Rgba8(channels) => channels,
        }
    }

    /// Packed width of a texel in bytes.
    pub fn bytes_per_pixel(self) -> u32 {
        self.channels().len() as u32
    }
}

/// Numeric interpretation of an individual channel.
#[derive(Clone, Copy, Debug, PartialEq)]
#[non_exhaustive]
pub enum ChannelEncoding {
    /// Unsigned byte divided by 255.
    Unorm8,
    /// Signed two's complement byte divided by 127, clamped at -1, then scaled.
    Snorm8 {
        /// Positive finite magnitude at full scale.
        scale: f64,
    },
}

/// Position of a stored rectangle within a larger raster.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MaskCrop {
    /// Full raster width and height.
    pub full_extent: [u32; 2],
    /// Top-left stored texel, including the rim.
    pub origin: [u32; 2],
    /// Border inside each edge of the stored rectangle.
    pub rim: u16,
}

/// Tightly packed frames, left to right and top to bottom.
/// No publisher shader code or device staging buffers are accepted.
#[derive(Clone, PartialEq)]
pub struct ShaderMask {
    width: u32,
    height: u32,
    frames: u32,
    format: MaskFormat,
    encodings: [ChannelEncoding; 4],
    crop: Option<MaskCrop>,
    time_base: Option<super::TimeBase>,
    bytes: Box<[u8]>,
}

impl fmt::Debug for ShaderMask {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ShaderMask")
            .field("dimensions", &self.dimensions())
            .finish_non_exhaustive()
    }
}

impl ShaderMask {
    /// Bind one distinct meaning per byte, initially encoded as UNORM.
    /// Reject zero extents, unaddressable products and trailing bytes.
    pub fn new(
        width: u32,
        height: u32,
        frames: u32,
        format: MaskFormat,
        bytes: Box<[u8]>,
    ) -> Result<Self, SceneError> {
        let len = width
            .checked_mul(height)
            .and_then(|n| n.checked_mul(frames))
            .and_then(|n| n.checked_mul(format.bytes_per_pixel()))
            .filter(|&n| n > 0)
            .ok_or(SceneError::Atlas)?;
        let channels = format.channels();
        if usize::try_from(len) != Ok(bytes.len())
            || frames > super::MAX_OPTIONS
            || channels
                .iter()
                .enumerate()
                .any(|(i, c)| channels[..i].contains(c))
        {
            return Err(SceneError::Atlas);
        }
        Ok(Self {
            width,
            height,
            frames,
            format,
            encodings: [ChannelEncoding::Unorm8; 4],
            crop: None,
            time_base: None,
            bytes,
        })
    }

    /// Specify exactly one encoding per channel, in storage order.
    pub fn with_encodings(mut self, encodings: &[ChannelEncoding]) -> Result<Self, SceneError> {
        if encodings.len() != self.format.channels().len()
            || encodings.iter().any(|e| matches!(e, ChannelEncoding::Snorm8 { scale } if !scale.is_finite() || *scale <= 0.0))
        {
            return Err(SceneError::Atlas);
        }
        self.encodings[..encodings.len()].copy_from_slice(encodings);
        Ok(self)
    }

    /// Attach a crop that fits the source and leaves a nonempty interior.
    /// Rim bytes are not checked for zero; enforce zero rims in a host
    /// verifier when clamp-to-edge smearing matters.
    pub fn with_crop(mut self, crop: MaskCrop) -> Result<Self, SceneError> {
        for (i, extent) in [self.width, self.height].into_iter().enumerate() {
            if !super::scene_budget::crop(crop.full_extent[i], crop.origin[i], extent, crop.rim) {
                return Err(SceneError::Atlas);
            }
        }
        self.crop = Some(crop);
        Ok(self)
    }

    /// Attach one sample block per stored frame.
    pub fn with_time_base(mut self, clock: super::TimeBase) -> Result<Self, SceneError> {
        clock.validate(self.frames)?;
        self.time_base = Some(clock);
        Ok(self)
    }

    /// Width, height and number of stored frames.
    pub fn dimensions(&self) -> [u32; 3] {
        [self.width, self.height, self.frames]
    }

    /// Ordered channel meanings.
    pub fn format(&self) -> MaskFormat {
        self.format
    }

    /// Per-channel numeric interpretations in storage order.
    pub fn encodings(&self) -> &[ChannelEncoding] {
        &self.encodings[..self.format.channels().len()]
    }

    /// Crop metadata, when only a window is stored.
    pub fn crop(&self) -> Option<MaskCrop> {
        self.crop
    }

    /// Optional recording clock.
    pub fn time_base(&self) -> Option<super::TimeBase> {
        self.time_base
    }

    /// Complete unpadded temporal array.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Minimum row pitch divisible by `align`. Zero and overflow are refused.
    pub fn padded_row_bytes(&self, align: u32) -> Result<u32, SceneError> {
        super::scene_budget::padded_row(self.width, self.format.bytes_per_pixel(), align)
            .ok_or(SceneError::Bytes)
    }

    /// One checked packed frame, without copying the data.
    pub fn frame(&self, index: u32) -> Option<&[u8]> {
        if index >= self.frames {
            return None;
        }
        let stride = self.bytes.len() / self.frames as usize;
        let start = index as usize * stride;
        self.bytes.get(start..start + stride)
    }

    pub(super) fn texels(&self) -> u64 {
        self.bytes.len() as u64 / u64::from(self.format.bytes_per_pixel())
    }

    pub(super) fn descriptor_bytes(&self) -> u64 {
        // Dimensions, format, optional crop and clock, channel and encoding tags.
        let mut bytes = 12
            + 1
            + 2
            + 18 * u64::from(self.crop.is_some())
            + self.time_base.map_or(0, super::TimeBase::bytes);
        for encoding in self.encodings() {
            bytes += match encoding {
                ChannelEncoding::Unorm8 => 2,
                ChannelEncoding::Snorm8 { .. } => 2 + 8,
            };
        }
        bytes
    }
}
