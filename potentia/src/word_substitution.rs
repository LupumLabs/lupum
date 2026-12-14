use core::fmt;

use crate::PathError;

/// An invalid stored generator image, before any incidence interpretation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImageError {
    /// Generator whose image does not fit its storage.
    pub arrow: usize,
    /// Required and available word capacity.
    pub source: PathError,
}
impl fmt::Display for ImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "generator {} image: {}", self.arrow, self.source)
    }
}
impl core::error::Error for ImageError {}

/// Finite words assigned to `A` generators, without an incidence claim.
///
/// Empty images erase generators; longer images expand them. Only each
/// declared prefix is meaningful. Storage padding is never substituted.
/// [`crate::PathMap`] checks these words against actual quiver endpoints.
#[derive(Clone, Copy, Debug)]
pub struct WordSubstitution<const A: usize, const IMAGE: usize> {
    words: [[usize; IMAGE]; A],
    lengths: [usize; A],
}

impl<const A: usize, const IMAGE: usize> WordSubstitution<A, IMAGE> {
    /// Check image lengths in generator order. Unused array slots are padding.
    pub fn new(words: [[usize; IMAGE]; A], lengths: [usize; A]) -> Result<Self, ImageError> {
        let mut arrow = 0;
        while arrow < A {
            if lengths[arrow] > IMAGE {
                return Err(ImageError {
                    arrow,
                    source: PathError::Capacity {
                        needed: lengths[arrow],
                        capacity: IMAGE,
                    },
                });
            }
            arrow += 1;
        }
        Ok(Self { words, lengths })
    }

    /// Copy complete proposed image words into caller-selected finite storage.
    pub fn from_words(images: [&[usize]; A]) -> Result<Self, ImageError> {
        let mut words = [[0; IMAGE]; A];
        let mut lengths = [0; A];
        for (arrow, image) in images.iter().enumerate() {
            if image.len() > IMAGE {
                return Err(ImageError {
                    arrow,
                    source: PathError::Capacity {
                        needed: image.len(),
                        capacity: IMAGE,
                    },
                });
            }
            words[arrow][..image.len()].copy_from_slice(image);
            lengths[arrow] = image.len();
        }
        Ok(Self { words, lengths })
    }

    /// The complete image of a generator, excluding padding.
    pub fn image(&self, arrow: usize) -> Option<&[usize]> {
        if arrow >= A {
            return None;
        }
        Some(self.image_at(arrow))
    }

    // Callers have established arrow < A; construction checked every length.
    pub(crate) fn image_at(&self, arrow: usize) -> &[usize] {
        &self.words[arrow][..self.lengths[arrow]]
    }

    /// Validate every input index and compute the complete substituted length.
    /// The first invalid index or arithmetic overflow refuses in word order.
    pub fn expanded_len(&self, word: &[usize]) -> Result<usize, PathError> {
        let mut length: usize = 0;
        let mut position = 0;
        while position < word.len() {
            let arrow = word[position];
            if arrow >= A {
                return Err(PathError::ArrowOutOfBounds {
                    position,
                    arrow,
                    arrows: A,
                });
            }
            length = match length.checked_add(self.lengths[arrow]) {
                Some(length) => length,
                None => return Err(PathError::LengthOverflow),
            };
            position += 1;
        }
        Ok(length)
    }

    /// Substitute all occurrences in forward order, including repeated ones.
    ///
    /// Preflight validates the whole word before testing output capacity. A
    /// capacity refusal reports the full required length and copies nothing.
    /// Input length, per-image capacity and output capacity are independent.
    pub fn expand<const OUTPUT: usize>(
        &self,
        word: &[usize],
    ) -> Result<ExpandedWord<OUTPUT>, PathError> {
        let length = self.expanded_len(word)?;
        if length > OUTPUT {
            return Err(PathError::Capacity {
                needed: length,
                capacity: OUTPUT,
            });
        }
        let mut output = ExpandedWord {
            word: [0; OUTPUT],
            length: 0,
        };
        let mut position = 0;
        while position < word.len() {
            let arrow = word[position];
            output.append(&self.words[arrow], self.lengths[arrow]);
            position += 1;
        }
        Ok(output)
    }

    /// Substitute `next` into every image, selecting a new per-image capacity.
    ///
    /// Every generator image is checked in order, even if a later application
    /// would not use it. A refusal identifies that generator and the complete
    /// expansion error. Empty images remain empty and padding is ignored.
    pub fn then<const B: usize, const NEXT: usize, const OUTPUT: usize>(
        &self,
        next: &WordSubstitution<B, NEXT>,
    ) -> Result<WordSubstitution<A, OUTPUT>, ImageError> {
        let mut words = [[0; OUTPUT]; A];
        let mut lengths = [0; A];
        let mut arrow = 0;
        while arrow < A {
            let expanded = match next.expand::<OUTPUT>(self.image_at(arrow)) {
                Ok(expanded) => expanded,
                Err(source) => return Err(ImageError { arrow, source }),
            };
            words[arrow] = expanded.word;
            lengths[arrow] = expanded.length;
            arrow += 1;
        }
        WordSubstitution::new(words, lengths)
    }
}

/// One complete substituted word. It has no quiver or incidence witness yet.
#[derive(Clone, Copy, Debug)]
pub struct ExpandedWord<const CAP: usize> {
    word: [usize; CAP],
    length: usize,
}

impl<const CAP: usize> ExpandedWord<CAP> {
    // expand's complete preflight establishes every source and output bound.
    fn append<const IMAGE: usize>(&mut self, image: &[usize; IMAGE], length: usize) {
        let mut position = 0;
        while position < length {
            self.word[self.length] = image[position];
            self.length += 1;
            position += 1;
        }
    }

    /// Number of substituted generators.
    pub const fn len(&self) -> usize {
        self.length
    }

    /// Whether every input occurrence was erased, or the input was empty.
    pub const fn is_empty(&self) -> bool {
        self.length == 0
    }

    /// Complete forward generator word, excluding storage padding.
    pub fn arrow_indices(&self) -> &[usize] {
        &self.word[..self.length]
    }
}

impl<const CAP: usize, const OTHER: usize> PartialEq<ExpandedWord<OTHER>> for ExpandedWord<CAP> {
    fn eq(&self, other: &ExpandedWord<OTHER>) -> bool {
        self.arrow_indices() == other.arrow_indices()
    }
}
impl<const CAP: usize> Eq for ExpandedWord<CAP> {}
