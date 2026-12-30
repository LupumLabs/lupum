use alloc::{borrow::ToOwned, string::String, vec::Vec};
use core::fmt;
use serde::{Deserialize, Serialize};

/// A recognized raster header with missing fields or invalid dimensions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ImageHeaderError(&'static str);

impl fmt::Display for ImageHeaderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl core::error::Error for ImageHeaderError {}

/// Recognized raster signature.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum ImageFormat {
    /// Portable Network Graphics.
    Png,
    /// JPEG start of frame.
    Jpeg,
    /// WebP in a RIFF container.
    Webp,
}

impl ImageFormat {
    /// Lowercase identifier used by the gateway.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Png => "png",
            Self::Jpeg => "jpeg",
            Self::Webp => "webp",
        }
    }
}

/// Raster fields advertised by a recognized prefix. No image is decoded.
#[derive(Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct ImageHeader {
    /// One of `png`, `jpeg` and `webp`.
    pub format: ImageFormat,
    /// Dimensions and compatibility with the display budget.
    pub image: KalosImageMetadata,
}

/// Read just the header, returning `None` for an unknown signature.
/// Success says nothing about the remaining bytes or checksums.
pub fn image_header(bytes: &[u8]) -> Result<Option<ImageHeader>, ImageHeaderError> {
    let (format, image) = if bytes.starts_with(b"\x89PNG\r\n\x1a\n") {
        (ImageFormat::Png, parse_png_header(bytes)?)
    } else if bytes.starts_with(&[0xff, 0xd8, 0xff]) {
        (ImageFormat::Jpeg, parse_jpeg_header(bytes)?)
    } else if bytes.starts_with(b"RIFF") && bytes.get(8..12) == Some(b"WEBP") {
        (ImageFormat::Webp, parse_webp_header(bytes)?)
    } else {
        return Ok(None);
    };
    Ok(Some(ImageHeader { format, image }))
}

/// Maximum pixel axis in `kalos-display`'s bounded RGBA raster target.
pub const KALOS_DISPLAY_MAX_AXIS: u32 = 2048;

/// Maximum pixel count in `kalos-display`'s `NaturalSize` admission bound (64 MiB RGBA).
pub const KALOS_DISPLAY_MAX_PIXELS: u64 = 1 << 24;

/// Closed catalogue of host-owned WGSL optical shader modes supported by `kalos-display`.
pub const KALOS_SHADER_MODES: [&str; 8] = [
    "original",
    "blueprint",
    "engraving",
    "glass",
    "halftone",
    "kaleidoscope",
    "prism",
    "relief",
];

/// Header-only raster image inspection metadata.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct KalosImageMetadata {
    /// Pixel width.
    pub width: u32,
    /// Pixel height.
    pub height: u32,
    /// Bits per channel, when advertised by the format header.
    pub bit_depth: Option<u8>,
    /// Human-readable color model (for example `"RGBA"`, `"RGB"`, `"YCbCr"`).
    pub color_model: String,
    /// Decoded 8-bit RGBA byte footprint (`width * height * 4`).
    pub decoded_rgba_bytes: u64,
    /// True when dimensions fit `kalos-display`'s `2048x2048` single-raster target directly.
    pub fits_kalos_display_direct: bool,
    /// True when pixel count fits `kalos-display`'s `NaturalSize::MAX_PIXELS` decode budget.
    pub fits_kalos_decode_budget: bool,
    /// Host-owned `kalos-display` WGSL optical shader modes compatible with this image.
    pub recommended_shader_modes: Vec<String>,
}

fn parse_png_header(bytes: &[u8]) -> Result<KalosImageMetadata, ImageHeaderError> {
    if bytes.len() < 29 || &bytes[12..16] != b"IHDR" {
        return Err(ImageHeaderError("PNG missing IHDR header chunk"));
    }
    if bytes[8..12] != 13_u32.to_be_bytes() {
        return Err(ImageHeaderError("invalid PNG IHDR length"));
    }
    let width = u32::from_be_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]);
    let height = u32::from_be_bytes([bytes[20], bytes[21], bytes[22], bytes[23]]);
    if !(1..=0x7fff_ffff).contains(&width) || !(1..=0x7fff_ffff).contains(&height) {
        return Err(ImageHeaderError("invalid PNG dimensions"));
    }
    if bytes[26] != 0 || bytes[27] != 0 || bytes[28] > 1 {
        return Err(ImageHeaderError("invalid PNG encoding methods"));
    }
    let bit_depth = bytes[24];
    let color_model = match (bytes[25], bit_depth) {
        (0, 1 | 2 | 4 | 8 | 16) => "Grayscale",
        (2, 8 | 16) => "RGB",
        (3, 1 | 2 | 4 | 8) => "Indexed",
        (4, 8 | 16) => "Grayscale+Alpha",
        (6, 8 | 16) => "RGBA",
        _ => return Err(ImageHeaderError("invalid PNG color type or bit depth")),
    };
    Ok(build_image_metadata(
        width,
        height,
        Some(bit_depth),
        color_model,
    ))
}

fn parse_jpeg_header(bytes: &[u8]) -> Result<KalosImageMetadata, ImageHeaderError> {
    let mut rest = &bytes[2..];
    for _ in 0..1024 {
        // Fill bytes can extend the marker prefix, never replace it.
        let Some((&0xff, tail)) = rest.split_first() else {
            return Err(ImageHeaderError("missing JPEG marker prefix"));
        };
        rest = tail;
        while let Some((&0xff, tail)) = rest.split_first() {
            rest = tail;
        }
        let Some((&marker, tail)) = rest.split_first() else {
            break;
        };
        rest = tail;
        match marker {
            0xd9 | 0xda => break,
            0x01 => continue,
            0x00 | 0x02..=0xbf | 0xd0..=0xd8 => {
                return Err(ImageHeaderError("invalid JPEG marker before frame"));
            }
            _ => {}
        }
        let &length = rest
            .first_chunk()
            .ok_or(ImageHeaderError("truncated JPEG marker length"))?;
        let (segment, tail) = rest
            .split_at_checked(usize::from(u16::from_be_bytes(length)))
            .filter(|(segment, _)| segment.len() >= 2)
            .ok_or(ImageHeaderError("malformed JPEG marker segment"))?;
        if matches!(marker, 0xc0..=0xc3 | 0xc5..=0xc7 | 0xc9..=0xcb | 0xcd..=0xcf) {
            return jpeg_frame(marker, &segment[2..]);
        }
        rest = tail;
    }
    Err(ImageHeaderError("JPEG missing start-of-frame (SOF) header"))
}

fn jpeg_frame(marker: u8, frame: &[u8]) -> Result<KalosImageMetadata, ImageHeaderError> {
    // ITU-T T.81, B.2.2. A frame has exactly one descriptor per component.
    let Some((&[depth, h1, h2, w1, w2, count], descriptors)) = frame.split_first_chunk() else {
        return Err(ImageHeaderError("truncated JPEG frame header"));
    };
    let (components, extra) = descriptors.as_chunks::<3>();
    let progressive = matches!(marker, 0xc2 | 0xc6 | 0xca | 0xce);
    if count == 0
        || (progressive && count > 4)
        || components.len() != usize::from(count)
        || !extra.is_empty()
    {
        return Err(ImageHeaderError("invalid JPEG component count"));
    }
    let lossless = matches!(marker, 0xc3 | 0xc7 | 0xcb | 0xcf);
    let valid_precision = match marker {
        0xc0 => depth == 8,
        _ if lossless => (2..=16).contains(&depth),
        _ => matches!(depth, 8 | 12),
    };
    if !valid_precision {
        return Err(ImageHeaderError("invalid JPEG sample precision"));
    }
    let mut seen = [false; 256];
    for &[id, sampling, table] in components {
        if seen[usize::from(id)]
            || !(1..=4).contains(&(sampling >> 4))
            || !(1..=4).contains(&(sampling & 15))
            || table > 3
            || (lossless && table != 0)
        {
            return Err(ImageHeaderError("invalid JPEG component descriptor"));
        }
        seen[usize::from(id)] = true;
    }
    let width = u32::from(u16::from_be_bytes([w1, w2]));
    let height = u32::from(u16::from_be_bytes([h1, h2]));
    if width == 0 || height == 0 {
        return Err(ImageHeaderError("JPEG SOF carries zero dimensions"));
    }
    let color_model = match count {
        1 => "Grayscale",
        3 => "YCbCr",
        4 => "CMYK/YCCK",
        _ => "Multi-channel",
    };
    Ok(build_image_metadata(
        width,
        height,
        Some(depth),
        color_model,
    ))
}

fn parse_webp_header(bytes: &[u8]) -> Result<KalosImageMetadata, ImageHeaderError> {
    let (header, prefix) = bytes
        .split_first_chunk::<20>()
        .ok_or(ImageHeaderError("truncated WebP header"))?;
    let riff = u32::from_le_bytes([header[4], header[5], header[6], header[7]]);
    let size = u32::from_le_bytes([header[16], header[17], header[18], header[19]]);
    // RIFF counts WEBP, the chunk header and the padded payload (RFC 9649, 2.4).
    // The prefix itself need only reach the end of the dimension record.
    if !riff.is_multiple_of(2) || riff > u32::MAX - 9 || u64::from(size) + 12 > u64::from(riff) {
        return Err(ImageHeaderError("invalid WebP chunk extent"));
    }
    let limit = usize::try_from(size).unwrap_or(usize::MAX);
    let payload = &prefix[..prefix.len().min(limit)];
    let (width, height, color_model) = match (&header[12..16], payload) {
        (b"VP8X", &[_, _, _, _, a, b, c, d, e, f, ..]) => {
            let w = u32::from_le_bytes([a, b, c, 0]) + 1;
            let h = u32::from_le_bytes([d, e, f, 0]) + 1;
            (w, h, "RGBA/Extended")
        }
        (b"VP8 ", &[tag, _, _, 0x9d, 0x01, 0x2a, a, b, c, d, ..]) if tag & 1 == 0 => {
            let w = u32::from(u16::from_le_bytes([a, b]) & 0x3FFF);
            let h = u32::from(u16::from_le_bytes([c, d]) & 0x3FFF);
            (w, h, "YUV420")
        }
        (b"VP8L", &[0x2f, a, b, c, d, ..]) if d >> 5 == 0 => {
            let bits = u32::from_le_bytes([a, b, c, d]);
            let w = (bits & 0x3FFF) + 1;
            let h = ((bits >> 14) & 0x3FFF) + 1;
            (w, h, "RGBA/Lossless")
        }
        (b"VP8X" | b"VP8 " | b"VP8L", _) => {
            return Err(ImageHeaderError(
                "invalid or truncated WebP dimension record",
            ));
        }
        _ => return Err(ImageHeaderError("unsupported WebP chunk type")),
    };
    if width == 0 || height == 0 {
        return Err(ImageHeaderError("WebP header carries zero dimensions"));
    }
    Ok(build_image_metadata(width, height, Some(8), color_model))
}

fn build_image_metadata(
    width: u32,
    height: u32,
    bit_depth: Option<u8>,
    color_model: &str,
) -> KalosImageMetadata {
    let pixels = u64::from(width) * u64::from(height);
    let decoded_rgba_bytes = pixels.saturating_mul(4);
    let fits_direct = width <= KALOS_DISPLAY_MAX_AXIS && height <= KALOS_DISPLAY_MAX_AXIS;
    let fits_budget = pixels > 0 && pixels <= KALOS_DISPLAY_MAX_PIXELS;
    KalosImageMetadata {
        width,
        height,
        bit_depth,
        color_model: color_model.into(),
        decoded_rgba_bytes,
        fits_kalos_display_direct: fits_direct,
        fits_kalos_decode_budget: fits_budget,
        recommended_shader_modes: KALOS_SHADER_MODES.iter().map(|s| (*s).to_owned()).collect(),
    }
}
