//! Bounded `serde` readers. A limit applies before text is copied and while a sequence is read,
//! and a size hint never sizes an allocation.
//!
//! `py/stack` compiles this file too, by its path, so that it can stay private in both. What it names
//! by `crate::` has to exist in both roots.

use alloc::vec::Vec;
use core::{fmt, marker::PhantomData};

use serde::{
    de::{Deserialize, Deserializer, Error, IntoDeserializer, MapAccess, SeqAccess, Visitor},
    forward_to_deserialize_any,
};

use crate::capability::PrincipalId;

/// Reads text through `parse`, which sees the borrowed input before anything is copied.
pub(crate) fn text<'de, D, T, E>(
    deserializer: D,
    expecting: &'static str,
    parse: fn(&str) -> Result<T, E>,
) -> Result<T, D::Error>
where
    D: Deserializer<'de>,
    E: fmt::Display,
{
    struct Text<T, E> {
        expecting: &'static str,
        parse: fn(&str) -> Result<T, E>,
    }

    impl<T, E: fmt::Display> Visitor<'_> for Text<T, E> {
        type Value = T;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(self.expecting)
        }

        fn visit_str<X: Error>(self, raw: &str) -> Result<T, X> {
            (self.parse)(raw).map_err(X::custom)
        }
    }

    deserializer.deserialize_str(Text { expecting, parse })
}

/// Reads a [`PrincipalId`] for `deserialize_with`.
///
/// Its own decoder, in a module pinned to the Lean proofs, copies the text before it checks the
/// length.
pub(crate) fn principal<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<PrincipalId, D::Error> {
    text(deserializer, "a principal id", |raw| PrincipalId::new(raw))
}

/// Reads a struct or a word in its one written form.
///
/// A derived decoder also takes a struct as the bare list of its values, and a word as a map from it
/// to nothing. In a human-readable format each is a second spelling of the same value, and another
/// reader may refuse it. A binary format keeps the derived decoder, since it may write either form of
/// a struct.
pub(crate) struct Strict<D>(pub(crate) D);

impl<'de, D: Deserializer<'de>> Deserializer<'de> for Strict<D> {
    type Error = D::Error;

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, D::Error> {
        struct ByName<V>(V);

        impl<'de, V: Visitor<'de>> Visitor<'de> for ByName<V> {
            type Value = V::Value;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.0.expecting(f)
            }

            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<V::Value, A::Error> {
                self.0.visit_map(map)
            }
        }

        if self.0.is_human_readable() {
            self.0.deserialize_struct(name, fields, ByName(visitor))
        } else {
            self.0.deserialize_struct(name, fields, visitor)
        }
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        name: &'static str,
        variants: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, D::Error> {
        struct Word<V>(V);

        impl<'de, V: Visitor<'de>> Visitor<'de> for Word<V> {
            type Value = V::Value;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.0.expecting(f)
            }

            fn visit_str<E: Error>(self, raw: &str) -> Result<V::Value, E> {
                self.0.visit_enum(raw.into_deserializer())
            }
        }

        if self.0.is_human_readable() {
            // Not a string: some formats write the name of a variant without quotes.
            self.0.deserialize_identifier(Word(visitor))
        } else {
            self.0.deserialize_enum(name, variants, visitor)
        }
    }

    fn deserialize_any<V: Visitor<'de>>(self, _: V) -> Result<V::Value, D::Error> {
        Err(D::Error::custom("neither a struct nor a word"))
    }

    forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string bytes byte_buf option
        unit unit_struct newtype_struct seq tuple tuple_struct map identifier ignored_any
    }

    fn is_human_readable(&self) -> bool {
        self.0.is_human_readable()
    }
}

/// Value whose own decoder is derived, read through [`Strict`].
pub(crate) struct Strictly<T>(pub(crate) T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Strictly<T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        T::deserialize(Strict(deserializer)).map(Self)
    }
}

/// Reads a [`Strictly`] for `deserialize_with`.
pub(crate) fn strictly<'de, D, T>(deserializer: D) -> Result<T, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(Strict(deserializer))
}

/// Implements `Deserialize` for a struct whose every combination of fields is valid.
///
/// Deriving it would leave out [`Strict`].
macro_rules! decode_by_name {
    ($name:ident { $($(#[$attribute:meta])* $field:ident: $type:ty,)+ }) => {
        impl<'de> serde::Deserialize<'de> for $name {
            fn deserialize<D: serde::Deserializer<'de>>(
                deserializer: D,
            ) -> Result<Self, D::Error> {
                #[derive(serde::Deserialize)]
                #[serde(deny_unknown_fields)]
                struct $name { $($(#[$attribute])* $field: $type,)+ }

                let $name { $($field,)+ } =
                    serde::Deserialize::deserialize($crate::decode::Strict(deserializer))?;
                Ok(Self { $($field,)+ })
            }
        }
    };
}
pub(crate) use decode_by_name;

/// Sequence that decodes at most `MAX` elements and refuses one more.
pub(crate) struct Bounded<T, const MAX: usize>(pub(crate) Vec<T>);

impl<T, const MAX: usize> Default for Bounded<T, MAX> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<'de, T: Deserialize<'de>, const MAX: usize> Deserialize<'de> for Bounded<T, MAX> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Elements<T, const MAX: usize>(PhantomData<T>);

        impl<'de, T: Deserialize<'de>, const MAX: usize> Visitor<'de> for Elements<T, MAX> {
            type Value = Vec<T>;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "a list of at most {MAX} elements")
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Vec<T>, A::Error> {
                let mut elements = Vec::new();
                while let Some(element) = seq.next_element()? {
                    if elements.len() == MAX {
                        return Err(A::Error::custom(format_args!("more than {MAX} elements")));
                    }
                    elements.push(element);
                }
                Ok(elements)
            }
        }

        deserializer
            .deserialize_seq(Elements::<T, MAX>(PhantomData))
            .map(Self)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use serde::de::{IntoDeserializer, value::Error as ValueError};

    use super::*;
    use crate::spoor::Integrity;

    /// Text that can only be lent. Asking for an owned copy, or for anything else, is an error.
    #[derive(Clone, Copy)]
    pub(crate) struct Lent<'a>(pub(crate) &'a str);

    impl<'de> Deserializer<'de> for Lent<'de> {
        type Error = ValueError;

        fn deserialize_any<V: Visitor<'de>>(self, _: V) -> Result<V::Value, ValueError> {
            Err(ValueError::custom("asked for more than borrowed text"))
        }

        fn deserialize_str<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, ValueError> {
            visitor.visit_borrowed_str(self.0)
        }

        serde::forward_to_deserialize_any! {
            bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char string bytes byte_buf option
            unit unit_struct newtype_struct seq tuple tuple_struct map struct enum identifier
            ignored_any
        }
    }

    impl<'de> IntoDeserializer<'de, ValueError> for Lent<'de> {
        type Deserializer = Self;

        fn into_deserializer(self) -> Self {
            self
        }
    }

    #[test]
    fn a_principal_is_measured_before_it_is_copied() {
        assert!(PrincipalId::deserialize(Lent("ada")).is_err());
        assert_eq!(principal(Lent("ada")).unwrap().as_str(), "ada");
    }

    #[test]
    fn a_word_is_read_as_the_name_that_a_format_writes() {
        /// The name of a variant, in a format that does not write it as text.
        struct Bare(&'static str);

        impl<'de> Deserializer<'de> for Bare {
            type Error = ValueError;

            fn deserialize_any<V: Visitor<'de>>(self, _: V) -> Result<V::Value, ValueError> {
                Err(ValueError::custom("asked for more than a name"))
            }

            fn deserialize_identifier<V: Visitor<'de>>(
                self,
                visitor: V,
            ) -> Result<V::Value, ValueError> {
                visitor.visit_borrowed_str(self.0)
            }

            serde::forward_to_deserialize_any! {
                bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string bytes byte_buf
                option unit unit_struct newtype_struct seq tuple tuple_struct map struct enum
                ignored_any
            }
        }

        assert_eq!(strictly(Bare("untrusted")), Ok(Integrity::Untrusted));
        assert!(strictly::<_, Integrity>(Bare("Untrusted")).is_err());
        assert!(strictly::<_, Integrity>(Bare("public")).is_err());
    }
}
