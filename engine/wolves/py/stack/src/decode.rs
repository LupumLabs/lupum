//! The bounded readers of `wolves`, from the same source, and two that only these modules need.
//!
//! They are private there, and must not become public for the sake of this crate.

use serde::{
    de::{Deserializer, Error, VariantAccess, Visitor},
    forward_to_deserialize_any,
};

#[path = "../../../src/decode.rs"]
mod shared;
pub(crate) use shared::{Bounded, Strict, Strictly, decode_by_name, principal, strictly, text};

/// The fields of an enum variant, to be read as a struct of their own.
pub(crate) struct Fields<A> {
    pub(crate) variant: A,
    pub(crate) human_readable: bool,
}

impl<'de, A: VariantAccess<'de>> Deserializer<'de> for Fields<A> {
    type Error = A::Error;

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        _: &'static str,
        fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, A::Error> {
        self.variant.struct_variant(fields, visitor)
    }

    fn deserialize_any<V: Visitor<'de>>(self, _: V) -> Result<V::Value, A::Error> {
        Err(A::Error::custom("not a struct"))
    }

    forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string bytes byte_buf option
        unit unit_struct newtype_struct seq tuple tuple_struct map enum identifier ignored_any
    }

    fn is_human_readable(&self) -> bool {
        self.human_readable
    }
}

/// Implements `Deserialize` for an enum of words, written in `snake_case`.
///
/// Deriving it would leave out [`Strict`].
macro_rules! decode_word {
    ($name:ident { $($word:ident,)+ }) => {
        // Does not compile when a word is missing from the list.
        const _: fn($name) = |word| match word {
            $($name::$word => {})+
        };
        // Nor when the list has another order, by which binary formats number the words.
        const _: () = {
            let given = [$($name::$word as usize),+];
            let mut index = 0;
            while index < given.len() {
                assert!(given[index] == index);
                index += 1;
            }
        };

        impl<'de> serde::Deserialize<'de> for $name {
            fn deserialize<D: serde::Deserializer<'de>>(
                deserializer: D,
            ) -> Result<Self, D::Error> {
                #[derive(serde::Deserialize)]
                #[serde(rename_all = "snake_case")]
                enum $name { $($word,)+ }

                $crate::decode::strictly(deserializer).map(|word| match word {
                    $($name::$word => Self::$word,)+
                })
            }
        }
    };
}
pub(crate) use decode_word;
