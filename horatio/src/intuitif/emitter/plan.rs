use super::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn identity_fields(id: &Value) -> Result<Vec<String>> {
    let mut out = vec![
        id["name"].as_str().unwrap_or_default().to_owned(),
        canonical(&id["provenance"])?,
        canonical(&id["signature"]["output"])?,
        canonical(&id["genericArgs"])?,
        canonical(&id["traitBindings"])?,
    ];
    for ty in array(&id["signature"]["inputs"], None, "identity fields")? {
        out.push(canonical(ty)?);
    }
    Ok(out)
}
pub(super) fn primitive_fields(value: &Value) -> Result<Vec<String>> {
    if let Some(identity) = value.get("opaque") {
        let mut out = vec!["opaque".to_owned()];
        out.extend(identity_fields(identity)?);
        return Ok(out);
    }
    let v = &value["builtin"];
    let mut out = vec![
        "builtin".to_owned(),
        v["name"].as_str().unwrap_or_default().to_owned(),
        String::new(),
        canonical(&v["signature"]["output"])?,
        canonical(&v["instantiation"])?,
        String::new(),
    ];
    for ty in array(&v["signature"]["inputs"], None, "primitive fields")? {
        out.push(canonical(ty)?);
    }
    Ok(out)
}
#[cfg_attr(not(test), derive(Clone))]
#[derive(Debug)]
pub(super) enum Tree {
    Leaf {
        index: usize,
        rank: usize,
    },
    Branch {
        field: usize,
        offset: isize,
        node: usize,
        branches: Vec<(usize, Tree)>,
    },
}

#[cfg(test)]
thread_local! {
    static TREE_CLONES_LEFT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
impl Clone for Tree {
    fn clone(&self) -> Self {
        TREE_CLONES_LEFT.with(|remaining| {
            if let Some(count) = remaining.get() {
                assert!(count > 0, "partitioning cloned an owned subtree");
                remaining.set(Some(count - 1));
            }
        });
        match self {
            Self::Leaf { index, rank } => Self::Leaf {
                index: *index,
                rank: *rank,
            },
            Self::Branch {
                field,
                offset,
                node,
                branches,
            } => Self::Branch {
                field: *field,
                offset: *offset,
                node: *node,
                branches: branches.clone(),
            },
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Step {
    pub node: usize,
    pub field: usize,
    pub offset: isize,
    pub branch: usize,
    pub value: usize,
}

#[derive(Clone, Debug)]
pub(super) struct Info {
    pub records: Vec<Vec<String>>,
    pub tree: Option<Tree>,
    pub nodes: Vec<Tree>,
    pub order: Vec<usize>,
    pub ranks: BTreeMap<usize, usize>,
    pub paths: BTreeMap<usize, Vec<Step>>,
}
#[derive(Clone, Debug)]
pub(super) struct Plan {
    pub identity: Info,
    pub primitive: Info,
    pub strings: Vec<String>,
}

impl Plan {
    pub fn new(projection: &Value) -> Result<Self> {
        let identities = array(&projection["callables"], None, "plan")?
            .iter()
            .map(|c| identity_fields(&c["identity"]))
            .collect::<Result<Vec<_>>>()?;
        let primitives = array(&projection["contracts"], None, "plan")?
            .iter()
            .map(|c| primitive_fields(&c["key"]))
            .collect::<Result<Vec<_>>>()?;
        let mut selected = BTreeSet::new();
        let identity = Info::new(identities, &mut selected)?;
        let primitive = Info::new(primitives, &mut selected)?;
        Ok(Self {
            identity,
            primitive,
            strings: selected.into_iter().collect(),
        })
    }
}
impl Info {
    fn new(records: Vec<Vec<String>>, selected: &mut BTreeSet<String>) -> Result<Self> {
        let tree = if records.is_empty() {
            None
        } else {
            Some(exact_tree(
                &records,
                &(0..records.len()).collect::<Vec<_>>(),
            )?)
        };
        let mut result = Self {
            records,
            tree,
            nodes: Vec::new(),
            order: Vec::new(),
            ranks: BTreeMap::new(),
            paths: BTreeMap::new(),
        };
        if let Some(mut tree) = result.tree.take() {
            result.allocate(&mut tree, &[], selected);
            result.tree = Some(tree);
        }
        Ok(result)
    }
    fn allocate(&mut self, tree: &mut Tree, path: &[Step], selected: &mut BTreeSet<String>) {
        match tree {
            Tree::Leaf { index, rank } => {
                *rank = self.order.len();
                self.order.push(*index);
                self.ranks.insert(*index, *rank);
                self.paths.insert(*index, path.to_owned());
                for step in path {
                    selected.insert(field(&self.records, *index, step.field).to_owned());
                }
            }
            Tree::Branch {
                field,
                offset,
                node,
                branches,
            } => {
                *node = self.nodes.len();
                let n = *node;
                self.nodes.push(Tree::Leaf { index: 0, rank: 0 });
                for (branch, (value, child)) in branches.iter_mut().enumerate() {
                    let mut nested = path.to_vec();
                    nested.push(Step {
                        node: n,
                        field: *field,
                        offset: *offset,
                        branch,
                        value: *value,
                    });
                    self.allocate(child, &nested, selected);
                }
                self.nodes[n] = tree.clone();
            }
        }
    }
}
fn field(records: &[Vec<String>], index: usize, column: usize) -> &str {
    records[index]
        .get(column)
        .map(String::as_str)
        .unwrap_or_default()
}
fn exact_tree(records: &[Vec<String>], indices: &[usize]) -> Result<Tree> {
    if indices.len() == 1 {
        return Ok(Tree::Leaf {
            index: indices[0],
            rank: 0,
        });
    }
    let mut best = None;
    for column in 0..indices
        .iter()
        .map(|i| records[*i].len())
        .max()
        .unwrap_or_default()
    {
        let mut groups = BTreeSet::new();
        for index in indices {
            groups.insert(field(records, *index, column));
        }
        if groups.len() > 1 {
            let cost = indices.iter().try_fold(0usize, |cost, i| {
                cost.checked_add(field(records, *i, column).len())
                    .ok_or_else(score_limit)
            })?;
            let score = (cost, std::cmp::Reverse(groups.len()), column);
            if best.is_none_or(|known| score < known) {
                best = Some(score);
            }
        }
    }
    helpers::need(
        best.is_some(),
        Code::ProofObservationCollision,
        "Nodup hints",
        "full equality fields coincide",
    )?;
    let (_, _, column) = best.expect("checked distinguishing field");
    let mut groups: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for index in indices {
        groups
            .entry(field(records, *index, column))
            .or_default()
            .push(*index);
    }
    let branches = groups
        .into_iter()
        .map(|(text, group)| exact_tree(records, &group).map(|tree| (text.to_owned(), tree)))
        .collect::<Result<Vec<_>>>()?;
    coordinates(column, branches)
}
fn score_limit() -> Error {
    Error::new(
        Code::ResourceLimit,
        "Nodup hints",
        "plan score or offset exceeds usize/isize",
    )
}

// Keep scoring scratch outside recursive partition frames. Only a score and
// byte position survive a candidate; strings and subtrees stay borrowed.
fn best_coordinate(branches: &[(String, Tree)]) -> Result<Option<usize>> {
    let mut best = None;
    for position in 0..branches.first().map_or(0, |(text, _)| text.len()) {
        let mut counts = [0usize; 256];
        let mut distinct = 0;
        let mut score = 0usize;
        for (text, _) in branches {
            let count = &mut counts[usize::from(text.as_bytes()[position])];
            distinct += usize::from(*count == 0);
            // (count + 1)^2 - count^2 = 2 * count + 1.
            score = count
                .checked_mul(2)
                .and_then(|n| n.checked_add(1))
                .and_then(|n| score.checked_add(n))
                .ok_or_else(score_limit)?;
            *count = count.checked_add(1).ok_or_else(score_limit)?;
        }
        if distinct > 1 {
            let candidate = (score, position);
            if best.is_none_or(|known| candidate < known) {
                best = Some(candidate);
            }
        }
    }
    Ok(best.map(|(_, position)| position))
}

fn coordinates(column: usize, branches: Vec<(String, Tree)>) -> Result<Tree> {
    if branches.len() == 1 {
        return Ok(branches.into_iter().next().expect("one branch").1);
    }
    let length = branches.first().map_or(0, |(text, _)| text.len());
    let offset = if branches.iter().any(|(text, _)| text.len() != length) {
        -1
    } else {
        let position = best_coordinate(&branches)?;
        helpers::need(
            position.is_some(),
            Code::ProofObservationCollision,
            "Nodup hints",
            "equal-length byte strings coincide",
        )?;
        isize::try_from(position.expect("checked distinguishing byte"))
            .map_err(|_| score_limit())?
    };
    let mut groups: BTreeMap<usize, Vec<(String, Tree)>> = BTreeMap::new();
    for (text, child) in branches {
        let value = if offset == -1 {
            text.len()
        } else {
            usize::from(text.as_bytes()[offset as usize])
        };
        groups.entry(value).or_default().push((text, child));
    }
    let mut groups = groups.into_iter().collect::<Vec<_>>();
    groups.sort_by_key(|(value, group)| (std::cmp::Reverse(group.len()), *value));
    Ok(Tree::Branch {
        field: column,
        offset,
        node: 0,
        branches: groups
            .into_iter()
            .map(|(value, group)| coordinates(column, group).map(|child| (value, child)))
            .collect::<Result<Vec<_>>>()?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emitter_repair_long_coordinates_respect_linear_subtree_copy_budget() {
        struct Reset(Option<usize>);
        impl Drop for Reset {
            fn drop(&mut self) {
                TREE_CLONES_LEFT.with(|remaining| remaining.set(self.0));
            }
        }
        let branches = vec![
            ("a".repeat(64 * 1024), Tree::Leaf { index: 0, rank: 0 }),
            ("b".repeat(64 * 1024), Tree::Leaf { index: 1, rank: 0 }),
        ];
        fn nodes(tree: &Tree) -> usize {
            match tree {
                Tree::Leaf { .. } => 1,
                Tree::Branch { branches, .. } => {
                    1 + branches.iter().map(|(_, tree)| nodes(tree)).sum::<usize>()
                }
            }
        }
        // Two linear copies are allowed. The old all-candidate algorithm would
        // exceed this after two byte positions, below 1 MiB rather than 8 GiB.
        let budget = 2 * branches.iter().map(|(_, tree)| nodes(tree)).sum::<usize>();
        let _reset = Reset(TREE_CLONES_LEFT.with(|remaining| remaining.replace(Some(budget))));
        let Tree::Branch {
            field,
            offset,
            branches,
            ..
        } = coordinates(3, branches).unwrap()
        else {
            panic!("distinct long names need a branch");
        };
        assert_eq!((field, offset), (3, 0));
        assert_eq!(
            branches.iter().map(|(byte, _)| *byte).collect::<Vec<_>>(),
            [97, 98]
        );
    }

    #[test]
    fn emitter_repair_coordinate_scores_ties_lengths_and_utf8_are_stable() {
        fn branch(names: &[&str]) -> Tree {
            coordinates(
                0,
                names
                    .iter()
                    .enumerate()
                    .map(|(index, text)| ((*text).to_owned(), Tree::Leaf { index, rank: 0 }))
                    .collect(),
            )
            .unwrap()
        }
        for (names, expected_offset, expected_values) in [
            (vec!["aa", "ab", "ac", "ba"], 1, vec![97, 98, 99]),
            (vec!["aa", "ab", "ba", "bb"], 0, vec![97, 98]),
            (vec!["", "a", "b", "zz"], -1, vec![1, 0, 2]),
            (vec!["éa", "éb"], 2, vec![97, 98]),
        ] {
            let Tree::Branch {
                offset, branches, ..
            } = branch(&names)
            else {
                panic!("distinct names need a branch");
            };
            assert_eq!(offset, expected_offset, "{names:?}");
            assert_eq!(
                branches.iter().map(|(value, _)| *value).collect::<Vec<_>>(),
                expected_values,
                "{names:?}"
            );
        }
    }
}
