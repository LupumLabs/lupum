//! Checks that a value has one written form. Shared with the tests of `py/stack`.

use std::{cell::RefCell, collections::BTreeSet, fmt::Debug};

use serde::{
    Deserialize, Deserializer, Serialize,
    de::{
        DeserializeOwned, DeserializeSeed, EnumAccess, Error as _, IntoDeserializer, MapAccess,
        SeqAccess, VariantAccess, Visitor,
        value::{MapDeserializer, SeqDeserializer},
    },
    forward_to_deserialize_any,
};

// Enums with their variants as they declare them, and so number them. `decode_word!` compares the
// others.
use super::DECLARED;

/// JSON whose fields keep their order.
#[derive(Clone, Debug, PartialEq)]
enum Json {
    Null,
    Number(u64),
    Text(String),
    List(Vec<Json>),
    Object(Vec<(String, Json)>),
}
use Json::{List, Null, Number, Object, Text};

impl<'de> Deserialize<'de> for Json {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Any;

        impl<'de> Visitor<'de> for Any {
            type Value = Json;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("JSON as these tests write it")
            }

            fn visit_unit<E>(self) -> Result<Json, E> {
                Ok(Null)
            }

            fn visit_u64<E>(self, number: u64) -> Result<Json, E> {
                Ok(Number(number))
            }

            fn visit_str<E>(self, text: &str) -> Result<Json, E> {
                Ok(Text(text.to_owned()))
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Json, A::Error> {
                let mut list = Vec::new();
                while let Some(element) = seq.next_element()? {
                    list.push(element);
                }
                Ok(List(list))
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Json, A::Error> {
                let mut fields = Vec::new();
                while let Some(field) = map.next_entry()? {
                    fields.push(field);
                }
                Ok(Object(fields))
            }
        }

        deserializer.deserialize_any(Any)
    }
}

impl std::fmt::Display for Json {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let comma = |index| if index > 0 { "," } else { "" };
        match self {
            Null => f.write_str("null"),
            Number(number) => write!(f, "{number}"),
            Text(text) => write!(f, "{text:?}"),
            List(list) => {
                f.write_str("[")?;
                for (index, element) in list.iter().enumerate() {
                    write!(f, "{}{element}", comma(index))?;
                }
                f.write_str("]")
            }
            Object(fields) => {
                f.write_str("{")?;
                for (index, (name, value)) in fields.iter().enumerate() {
                    write!(f, "{}{name:?}:{value}", comma(index))?;
                }
                f.write_str("}")
            }
        }
    }
}

impl Json {
    /// What stands for no value where this node stands for one, or the other way round. A reader may
    /// take it, but not for the same.
    fn emptied(&self) -> Json {
        match self {
            Null => List(vec![]),
            _ => Null,
        }
    }

    /// Other spellings of the value that this node writes. Its reader should know none of them.
    fn respelled(&self) -> Vec<Json> {
        let mut others = match self {
            Null => vec![Text("null".to_owned()), Object(vec![])],
            Number(number) => vec![Text(number.to_string())],
            // A derived decoder reads this as a word.
            Text(text) => vec![Object(vec![(text.clone(), Null)])],
            List(_) => vec![Object(vec![])],
            Object(fields) => {
                let mut repeated = fields.clone();
                repeated.push(fields[0].clone());
                let mut unknown = fields.clone();
                unknown.push(("note".to_owned(), Null));
                // A derived decoder reads the first as a struct.
                let values = fields.iter().map(|(_, value)| value.clone()).collect();
                vec![List(values), Object(repeated), Object(unknown)]
            }
        };
        others.push(List(vec![self.clone()]));
        others
    }

    /// This object without one of its fields that says something.
    fn shortened(&self) -> Vec<Json> {
        let Object(fields) = self else { return vec![] };
        let empty = |value: &Json| *value == Null || *value == List(vec![]);
        (0..fields.len())
            .filter(|&index| !empty(&fields[index].1))
            .map(|index| {
                let mut fields = fields.clone();
                fields.remove(index);
                Object(fields)
            })
            .collect()
    }

    /// This value with exactly one node changed, for every node and change, and whether a reader may
    /// take the result for another value.
    fn variants(&self) -> Vec<(Json, bool)> {
        let mut all: Vec<_> = self
            .respelled()
            .into_iter()
            .map(|node| (node, false))
            .collect();
        all.push((self.emptied(), true));
        all.extend(self.shortened().into_iter().map(|node| (node, true)));
        match self {
            Null | Number(_) | Text(_) => {}
            List(list) => {
                for (index, element) in list.iter().enumerate() {
                    all.extend(element.variants().into_iter().map(|(variant, other)| {
                        let mut list = list.clone();
                        list[index] = variant;
                        (List(list), other)
                    }));
                }
            }
            Object(fields) => {
                for (index, (_, value)) in fields.iter().enumerate() {
                    all.extend(value.variants().into_iter().map(|(variant, other)| {
                        let mut fields = fields.clone();
                        fields[index].1 = variant;
                        (Object(fields), other)
                    }));
                }
            }
        }
        all
    }
}

/// A binary format: it says that no human reads it, and writes structs and enums by position or by
/// name.
struct Binary {
    value: Json,
    names: bool,
}

type Error = serde::de::value::Error;

impl Binary {
    fn part(&self, value: Json) -> Self {
        let names = self.names;
        Self { value, names }
    }
}

thread_local! {
    /// Names of the structs and enums that were asked for, in order.
    static ASKED: RefCell<BTreeSet<&'static str>> = const { RefCell::new(BTreeSet::new()) };
}

impl<'de> Deserializer<'de> for Binary {
    type Error = Error;

    fn deserialize_any<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        match self.value.clone() {
            Null => visitor.visit_unit(),
            Number(number) => visitor.visit_u64(number),
            Text(text) => visitor.visit_string(text),
            List(list) => {
                let list = list.into_iter().map(|element| self.part(element));
                visitor.visit_seq(SeqDeserializer::new(list))
            }
            Object(fields) if self.names => {
                let fields = fields
                    .into_iter()
                    .map(|(name, value)| (name, self.part(value)));
                visitor.visit_map(MapDeserializer::new(fields))
            }
            Object(fields) => {
                let values = fields.into_iter().map(|(_, value)| self.part(value));
                visitor.visit_seq(SeqDeserializer::new(values))
            }
        }
    }

    fn deserialize_option<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Error> {
        match self.value {
            Null => visitor.visit_none(),
            _ => visitor.visit_some(self),
        }
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        of: &'static str,
        names: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Error> {
        let (name, fields) = match self.value.clone() {
            Text(word) => (word, None),
            Object(mut fields) if fields.len() == 1 => {
                let (name, fields) = fields.remove(0);
                (name, Some(self.part(fields)))
            }
            _ => return Err(Error::custom("not an enum")),
        };
        for (_, declared) in DECLARED.iter().filter(|(name, _)| *name == of) {
            assert_eq!(names, *declared, "{of}");
        }
        ASKED.with_borrow_mut(|asked| asked.insert(of));
        let index = names.iter().position(|known| *known == name);
        let index = index.filter(|_| !self.names).map(|index| index as u32);
        visitor.visit_enum(Variant {
            name,
            index,
            fields,
        })
    }

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        _: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Error> {
        ASKED.with_borrow_mut(|asked| asked.insert(name));
        self.deserialize_any(visitor)
    }

    fn deserialize_identifier<V: Visitor<'de>>(self, _: V) -> Result<V::Value, Error> {
        Err(Error::custom("asked for a name"))
    }

    fn is_human_readable(&self) -> bool {
        false
    }

    forward_to_deserialize_any! {
        bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string bytes byte_buf unit
        unit_struct newtype_struct seq tuple tuple_struct map ignored_any
    }
}

/// An enum variant with fields. Some formats, such as RON, do not take it for one with a value.
struct Variant {
    name: String,
    index: Option<u32>,
    fields: Option<Binary>,
}

impl<'de> EnumAccess<'de> for Variant {
    type Error = Error;
    type Variant = Self;

    fn variant_seed<S: DeserializeSeed<'de>>(self, seed: S) -> Result<(S::Value, Self), Error> {
        let kind = match self.index {
            Some(index) => seed.deserialize(index.into_deserializer()),
            None => seed.deserialize(self.name.as_str().into_deserializer()),
        };
        kind.map(|kind: S::Value| (kind, self))
    }
}

impl<'de> VariantAccess<'de> for Variant {
    type Error = Error;

    fn unit_variant(self) -> Result<(), Error> {
        match self.fields {
            None => Ok(()),
            Some(_) => Err(Error::custom("a variant with fields")),
        }
    }

    fn newtype_variant_seed<S: DeserializeSeed<'de>>(self, _: S) -> Result<S::Value, Error> {
        Err(Error::custom("a variant with fields"))
    }

    fn tuple_variant<V: Visitor<'de>>(self, _: usize, _: V) -> Result<V::Value, Error> {
        Err(Error::custom("a variant with fields"))
    }

    fn struct_variant<V: Visitor<'de>>(
        self,
        _: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Error> {
        let fields = self.fields.ok_or(Error::custom("a word"))?;
        fields.deserialize_any(visitor)
    }
}

impl<'de> IntoDeserializer<'de> for Binary {
    type Deserializer = Self;

    fn into_deserializer(self) -> Self {
        self
    }
}

/// Checks that `json` is the one form of a value, both ways, and that a binary format says the same.
///
/// `types` are the structs and enums in it, by name. A derived writer passes these names on, and a format that
/// writes them, such as RON, refuses a reader that asks for another.
pub(crate) fn round_trip<T: DeserializeOwned + Serialize + Debug + PartialEq>(
    json: &str,
    types: &[&str],
) {
    let value = serde_json::from_str::<T>(json).unwrap_or_else(|error| panic!("{json}: {error}"));
    let tree: Json = serde_json::from_str(json).unwrap();
    assert_eq!(tree.to_string(), json);
    for names in [false, true] {
        let binary = Binary {
            value: tree.clone(),
            names,
        };
        assert_eq!(T::deserialize(binary).unwrap(), value, "{json}");
        assert!(ASKED.take().into_iter().eq(types.iter().copied()), "{json}");
    }
    for (variant, other) in tree.variants() {
        if let Ok(read) = serde_json::from_str::<T>(&variant.to_string()) {
            assert!(other && read != value, "{variant}");
        }
    }
    assert_eq!(serde_json::to_string(&value).unwrap(), json);
}
