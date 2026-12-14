//! Exhaust the stated finite grammar, including the fold's allocation history.

use potentia::{Incidence, PathError, Quiv};
use vav::{
    boolean,
    quiver::{BindingError, InterpretError, Telescope, ViewError},
    telescope::{
        Context, Environment, Field, Value,
        substitution::{ExpansionError, Substitution, Term, View},
    },
    vector,
};

const MAPS: usize = 24;
const WORD_LENGTH: usize = 3;
const ALLOWANCE: usize = 6;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BooleanImage {
    Input,
    Literal(bool),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VectorImage {
    Input,
    Literal { length: usize, bits: usize },
}
impl VectorImage {
    fn charge(self) -> usize {
        match self {
            Self::Input => 0,
            Self::Literal { length, .. } => length,
        }
    }
    fn entries(self) -> Vec<bool> {
        let Self::Literal { length, bits } = self else {
            panic!("an input projection has no closed entries")
        };
        (0..length).map(|index| (bits >> index) & 1 != 0).collect()
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Meaning {
    boolean: BooleanImage,
    vector: VectorImage,
}
impl Meaning {
    fn admit(self, context: &Context) -> Substitution<'_, '_> {
        let boolean = match self.boolean {
            BooleanImage::Input => Term::Parameter(0),
            BooleanImage::Literal(bit) => Term::Literal(Value::Boolean(bit)),
        };
        let (length, vector) = match self.vector {
            VectorImage::Input => (Term::Parameter(1), Term::Parameter(2)),
            VectorImage::Literal { length, .. } => (
                Term::Literal(Value::Length(length)),
                Term::Literal(Value::Vector(self.vector.entries())),
            ),
        };
        Substitution::new(context, context, vec![boolean, length, vector]).unwrap()
    }
}
fn context() -> Context {
    Context::new(vec![Field::Boolean, Field::Length, Field::Vector(1)]).unwrap()
}
fn grammar() -> [Meaning; MAPS] {
    // For each Boolean image: one dependent projection and all 1+2+4 literals.
    let mut vectors = vec![VectorImage::Input];
    for length in 0..=2 {
        for bits in 0..1 << length {
            vectors.push(VectorImage::Literal { length, bits });
        }
    }
    std::array::from_fn(|index| Meaning {
        boolean: [
            BooleanImage::Input,
            BooleanImage::Literal(false),
            BooleanImage::Literal(true),
        ][index / vectors.len()],
        vector: vectors[index % vectors.len()],
    })
}
fn words() -> impl Iterator<Item = Vec<usize>> {
    (0..=WORD_LENGTH).flat_map(|length| {
        (0..MAPS.pow(length as u32)).map(move |mut number| {
            (0..length)
                .map(|_| {
                    let arrow = number % MAPS;
                    number /= MAPS;
                    arrow
                })
                .collect()
        })
    })
}
fn oracle(word: &[usize], maps: &[Meaning; MAPS]) -> Meaning {
    // Closed-form last-writer semantics, independent of substitution composition.
    Meaning {
        boolean: word
            .iter()
            .rev()
            .map(|&index| maps[index].boolean)
            .find(|image| matches!(image, BooleanImage::Literal(_)))
            .unwrap_or(BooleanImage::Input),
        vector: word
            .iter()
            .rev()
            .map(|&index| maps[index].vector)
            .find(|image| matches!(image, VectorImage::Literal { .. }))
            .unwrap_or(VectorImage::Input),
    }
}
fn charges(word: &[usize], maps: &[Meaning; MAPS]) -> Vec<usize> {
    (1..=word.len())
        .map(|end| oracle(&word[..end], maps).vector.charge())
        .collect()
}
fn refusal(word: &[usize], charges: &[usize], budget: usize) -> Option<InterpretError> {
    let mut spent = 0;
    for (position, &required) in charges.iter().enumerate() {
        if spent + required > budget {
            return Some(InterpretError::Composition {
                position,
                arrow: word[position],
                source: ExpansionError::Entries {
                    field: 2,
                    required,
                    remaining: budget - spent,
                },
            });
        }
        spent += required;
    }
    None
}
fn observe(map: &Substitution<'_, '_>) -> Meaning {
    let [boolean, length, vector] = map.terms() else {
        panic!("the complete finite context has three fields")
    };
    let boolean = match boolean {
        Term::Parameter(0) => BooleanImage::Input,
        Term::Literal(Value::Boolean(bit)) => BooleanImage::Literal(*bit),
        _ => panic!("Boolean image escaped the finite grammar"),
    };
    let vector = match (length, vector) {
        (Term::Parameter(1), Term::Parameter(2)) => VectorImage::Input,
        (Term::Literal(Value::Length(length)), Term::Literal(Value::Vector(entries))) => {
            assert_eq!(*length, entries.len());
            assert!(*length <= 2);
            VectorImage::Literal {
                length: *length,
                bits: entries
                    .iter()
                    .enumerate()
                    .fold(0, |bits, (index, &bit)| bits | (usize::from(bit) << index)),
            }
        }
        _ => panic!("dependent vector image escaped the finite grammar"),
    };
    Meaning { boolean, vector }
}
#[derive(Debug, PartialEq, Eq)]
struct Values {
    boolean: bool,
    length: usize,
    entries: Vec<bool>,
}
fn values<'a>(get: impl Fn(usize) -> Option<&'a Value>) -> Values {
    let Some(Value::Boolean(boolean)) = get(0) else {
        panic!("Boolean field missing")
    };
    let Some(Value::Length(length)) = get(1) else {
        panic!("length field missing")
    };
    let Some(Value::Vector(entries)) = get(2) else {
        panic!("vector field missing")
    };
    Values {
        boolean: *boolean,
        length: *length,
        entries: entries.clone(),
    }
}
fn inputs(context: &Context) -> Vec<Environment<'_>> {
    [false, true]
        .into_iter()
        .flat_map(|bit| {
            (0..=2).flat_map(move |length| {
                (0..1 << length).map(move |bits| {
                    Environment::new(
                        context,
                        vec![
                            Value::Boolean(bit),
                            Value::Length(length),
                            Value::Vector(VectorImage::Literal { length, bits }.entries()),
                        ],
                    )
                    .unwrap()
                })
            })
        })
        .collect()
}
fn negate() -> vector::Program {
    let term = boolean::Program::parse(
        "fn negate(input: ::core::primitive::bool) -> ::core::primitive::bool { !input }"
            .parse()
            .unwrap(),
    )
    .unwrap()
    .lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    vector::Program::new(boolean::Quotation::new(term, bytes).unwrap()).unwrap()
}
fn check_view(view: &View<'_, '_>, expected: Meaning, input: &Environment<'_>) {
    let mut wanted = values(|index| input.values().get(index));
    if let BooleanImage::Literal(bit) = expected.boolean {
        wanted.boolean = bit;
    }
    if let VectorImage::Literal { length, .. } = expected.vector {
        wanted.length = length;
        wanted.entries = expected.vector.entries();
    }
    assert_eq!(values(|index| view.get(index)), wanted);
}

#[test]
fn finite_field_maps_preserve_laws_owners_and_exact_cumulative_refusals() {
    let context = context();
    let maps = grammar();
    let generators: [_; MAPS] = std::array::from_fn(|index| maps[index].admit(&context));
    let q = Quiv::new([&context], [Incidence::new(0, 0); MAPS]).unwrap();
    let interpretation =
        Telescope::new(&q, std::array::from_fn(|index| &generators[index])).unwrap();
    let input = inputs(&context);
    assert_eq!(input.len(), 14);
    let empty = q.vertex(0).unwrap().identity::<WORD_LENGTH>();
    let identity = interpretation.interpret(&empty, 0).unwrap();
    let mut counts = [0; 5];
    for word in words() {
        counts[0] += 1;
        let path = q.path::<WORD_LENGTH>(0, &word).unwrap();
        let expected = oracle(&word, &maps);
        let trace = charges(&word, &maps);
        let demand = trace.iter().sum::<usize>();
        for budget in 0..=ALLOWANCE {
            counts[1] += 1;
            let actual = interpretation.interpret(&path, budget);
            match refusal(&word, &trace, budget) {
                Some(error) => {
                    assert_eq!(actual.err(), Some(error), "word={word:?}, budget={budget}")
                }
                None => {
                    let image = actual.unwrap();
                    assert_eq!(
                        image.copied_entries(),
                        demand,
                        "word={word:?}, budget={budget}"
                    );
                    assert_eq!(observe(image.substitution()), expected, "word={word:?}");
                }
            }
        }
        let image = interpretation.interpret(&path, demand).unwrap();
        assert!(std::ptr::eq(image.interpretation(), &interpretation));
        assert!(std::ptr::eq(image.substitution().source(), &context));
        assert!(std::ptr::eq(image.substitution().target(), &context));
        assert_eq!(image.path(), &path);
        assert_eq!(path.then(&empty).unwrap(), path);
        assert_eq!(empty.then(&path).unwrap(), path);
        for cut in 0..=word.len() {
            counts[2] += 1;
            let prefix = path.subpath(0, cut).unwrap();
            let suffix = path.subpath(cut, word.len()).unwrap();
            assert_eq!(prefix.then(&suffix).unwrap(), path);
            let before = interpretation.interpret(&prefix, ALLOWANCE).unwrap();
            let after = interpretation.interpret(&suffix, ALLOWANCE).unwrap();
            let composed = after
                .substitution()
                .compose(before.substitution(), 2)
                .unwrap();
            assert_eq!(observe(&composed), expected, "word={word:?}, cut={cut}");
            assert!(std::ptr::eq(composed.source(), &context));
            assert!(std::ptr::eq(composed.target(), &context));
        }
        if word.len() == WORD_LENGTH {
            assert_eq!(
                q.path::<2>(0, &word).err(),
                Some(PathError::Capacity {
                    needed: 3,
                    capacity: 2
                })
            );
        }
        for (case, input) in input.iter().enumerate() {
            counts[3] += 1;
            let view = image.view(input).unwrap();
            check_view(&view, expected, input);
            let mut sequential = identity.substitution().apply(input, 2).unwrap();
            for &arrow in &word {
                sequential = generators[arrow].apply(&sequential, 2).unwrap();
            }
            assert_eq!(
                values(|index| view.get(index)),
                values(|index| sequential.values().get(index))
            );
            match expected.vector {
                VectorImage::Input => {
                    assert!(std::ptr::eq(view.get(2).unwrap(), &input.values()[2]))
                }
                VectorImage::Literal { .. } => {
                    let Term::Literal(value) = &image.substitution().terms()[2] else {
                        panic!("literal missing")
                    };
                    assert!(std::ptr::eq(view.get(2).unwrap(), value));
                }
            }
            // Binding consumes Program. Cover all input fibers on every generator,
            // plus an actual consumer for each longer construction history.
            if word.len() <= 1 || case == 0 {
                counts[4] += 1;
                let captured = negate().capture_view(view, 2).unwrap();
                let wanted = values(|index| captured.environment().get(index));
                for (index, bit) in wanted.entries.iter().enumerate() {
                    assert_eq!(captured.apply(index).unwrap().value(), !bit);
                }
                assert!(captured.apply(wanted.length).is_none());
                assert!(captured.apply(usize::MAX).is_none());
            }
        }
    }
    assert_eq!(counts, [14_425, 100_975, 57_073, 201_950, 14_750]);
    eprintln!(
        "finite laws: {} words, {} budgets, {} cuts, {} complete inputs, {} consumers",
        counts[0], counts[1], counts[2], counts[3], counts[4]
    );
}

#[test]
fn semantic_composition_does_not_make_construction_cost_additive() {
    let context = context();
    let literal = Meaning {
        boolean: BooleanImage::Input,
        vector: VectorImage::Literal { length: 1, bits: 1 },
    }
    .admit(&context);
    let identity = Substitution::identity(&context);
    let q = Quiv::new([&context], [Incidence::new(0, 0); 2]).unwrap();
    let interpretation = Telescope::new(&q, [&literal, &identity]).unwrap();
    let full = q.path::<3>(0, &[0, 1, 1]).unwrap();
    let prefix = full.subpath(0, 1).unwrap();
    let suffix = full.subpath(1, 3).unwrap();
    let before = interpretation.interpret(&prefix, 1).unwrap();
    let after = interpretation.interpret(&suffix, 0).unwrap();
    let composed = after
        .substitution()
        .compose(before.substitution(), 1)
        .unwrap();
    let direct = interpretation.interpret(&full, 3).unwrap();
    assert_eq!(observe(&composed), observe(direct.substitution()));
    assert_eq!(
        (
            before.copied_entries(),
            after.copied_entries(),
            direct.copied_entries()
        ),
        (1, 0, 3)
    );
    assert_eq!(
        interpretation.interpret(&full, 2).err(),
        Some(InterpretError::Composition {
            position: 2,
            arrow: 1,
            source: ExpansionError::Entries {
                field: 2,
                required: 1,
                remaining: 0
            },
        })
    );
    // Neither summing isolated folds nor adding a single final copy recovers the full trace.
    assert_ne!(
        before.copied_entries() + after.copied_entries(),
        direct.copied_entries()
    );
    assert_ne!(
        before.copied_entries() + after.copied_entries() + 1,
        direct.copied_entries()
    );
}

#[test]
fn finite_maps_refuse_foreign_carriers_and_equal_declaration_owners() {
    let context = context();
    let alias = Context::new(context.fields().to_vec()).unwrap();
    let maps = grammar();
    let generators: [_; MAPS] = std::array::from_fn(|index| maps[index].admit(&context));
    let q = Quiv::new([&context], [Incidence::new(0, 0); MAPS]).unwrap();
    let other = Quiv::new([&context], [Incidence::new(0, 0); MAPS]).unwrap();
    let wrong_owner = Quiv::new([&alias], [Incidence::new(0, 0); MAPS]).unwrap();
    assert_eq!(
        Telescope::new(
            &wrong_owner,
            std::array::from_fn(|index| &generators[index])
        )
        .err(),
        Some(BindingError {
            arrow: 0,
            endpoint: potentia::Endpoint::Source
        })
    );
    let interpretation =
        Telescope::new(&q, std::array::from_fn(|index| &generators[index])).unwrap();
    let aliases = inputs(&alias);
    for arrow in 0..MAPS {
        let path = q.path::<1>(0, &[arrow]).unwrap();
        let foreign = other.path::<1>(0, &[arrow]).unwrap();
        assert_eq!(
            interpretation.interpret(&foreign, ALLOWANCE).err(),
            Some(InterpretError::WrongQuiv)
        );
        let image = interpretation.interpret(&path, ALLOWANCE).unwrap();
        for input in &aliases {
            assert!(image.substitution().view(input).is_some());
            assert_eq!(image.view(input).err(), Some(ViewError));
        }
    }
}
