//! JSON shape and collection bounds for component requests.

use alloc::vec::Vec;
use core::{fmt, marker::PhantomData};
use serde::de::{
    Deserialize, Deserializer, Error, IgnoredAny, MapAccess, SeqAccess, Visitor,
    value::MapAccessDeserializer,
};

/// Require named fields even when `T` also accepts a positional sequence.
/// The decoder streams the original map directly into `T`.
pub struct Object<T>(pub T);

// Unit variants also accept externally tagged maps. Only names are public.
#[cfg(any(feature = "audit", feature = "media"))]
pub(crate) fn name<'de, D, T>(decoder: D) -> Result<T, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    use serde::de::IntoDeserializer;
    T::deserialize(alloc::string::String::deserialize(decoder)?.into_deserializer())
}

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Object<T> {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        decoder.deserialize_map(Fields(PhantomData)).map(Self)
    }
}

struct Fields<T>(PhantomData<fn() -> T>);

impl<'de, T: Deserialize<'de>> Visitor<'de> for Fields<T> {
    type Value = T;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a JSON object")
    }

    fn visit_map<M: MapAccess<'de>>(self, map: M) -> Result<T, M::Error> {
        T::deserialize(MapAccessDeserializer::new(map))
    }
}

pub(crate) fn list<'de, D, T, const LIMIT: usize>(decoder: D) -> Result<Vec<T>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    decoder.deserialize_seq(Items::<T, LIMIT>(PhantomData))
}

struct Items<T, const LIMIT: usize>(PhantomData<fn() -> T>);

impl<'de, T: Deserialize<'de>, const LIMIT: usize> Visitor<'de> for Items<T, LIMIT> {
    type Value = Vec<T>;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "at most {LIMIT} elements")
    }

    fn visit_seq<S: SeqAccess<'de>>(self, mut seq: S) -> Result<Vec<T>, S::Error> {
        let mut items = Vec::new();
        while items.len() < LIMIT {
            let Some(value) = seq.next_element()? else {
                return Ok(items);
            };
            items.push(value);
        }
        if seq.next_element::<IgnoredAny>()?.is_some() {
            return Err(S::Error::invalid_length(LIMIT + 1, &self));
        }
        Ok(items)
    }
}
