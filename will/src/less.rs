//! merciless: what a project's claims rest on, and what nothing rests on.
//!
//! Lean checks record the declaration graph of the modules they compile.
//! Joined with the claim graph, those graphs give each claim a *cone*: every
//! check, checked module, and declaration its argument reaches through
//! supports, models, and premises. A declaration in no cone is *unreached*,
//! and an open `sorry` *blocks* the claims whose cones hold it. These are the
//! facts pruning and repair start from: what can go, what a change touches,
//! and which open proof matters most. Every result is sorted, so it depends
//! only on the records.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::{Check, ClaimId, Declaration, Evaluator, EvidenceId, LeanModule, SupportEval};

/// Everything one claim's argument reaches.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Cone {
    /// Claims the argument passes through, the claim itself included.
    pub claims: BTreeSet<ClaimId>,
    /// Checks whose verdicts the argument uses.
    pub evidence: BTreeSet<EvidenceId>,
    /// Declarations of checked modules the claimed theorems reach.
    pub declarations: BTreeSet<String>,
    /// Checked modules that define those declarations.
    pub modules: BTreeSet<LeanModule>,
    /// Other modules those declarations use directly.
    pub reaches: BTreeSet<String>,
    /// Lean checks whose record holds no graph, or whose graph lacks a
    /// claimed theorem: the cone is incomplete until they run again.
    pub ungraphed: BTreeSet<EvidenceId>,
    /// Lean checks whose graph the cone used though their record is not
    /// current: the source may name more or less than the graph says.
    pub stale: BTreeSet<EvidenceId>,
}

impl Cone {
    /// Whether every graph the cone needed was recorded and is current.
    #[must_use]
    pub fn settled(&self) -> bool {
        self.ungraphed.is_empty() && self.stale.is_empty()
    }
}

/// Why pruning advice is withheld: graphs a claim depends on are missing or
/// stale, so a declaration that looks unreached may not be.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Withheld {
    /// Lean checks whose record holds no graph a claim needs.
    pub ungraphed: Vec<EvidenceId>,
    /// Lean checks whose recorded graph is not current.
    pub stale: Vec<EvidenceId>,
}

/// Declarations of one checked module that no claim's cone holds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unreached {
    /// The module.
    pub module: LeanModule,
    /// Whether a translation regenerates the module, so the remedy is a
    /// narrower translation rather than an edit.
    pub generated: bool,
    /// Declarations someone wrote that no claim's recorded proof terms use
    /// and that nothing else in the checked sources names, sorted. Absence
    /// from proof terms is not proof of disuse: recompile without one before
    /// removing it.
    pub declarations: Vec<String>,
    /// Written declarations no recorded proof term uses but the checked
    /// sources name, as `simp only [it]` would, sorted.
    pub mentioned: Vec<String>,
    /// Declarations Lean derived from written ones, sorted; they go with
    /// the declaration they derive from.
    pub auxiliary: Vec<String>,
}

/// A declaration that depends on `sorry`, and the claims it holds back.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Blocker {
    /// The declaration.
    pub declaration: String,
    /// The Lean check that found it.
    pub evidence: EvidenceId,
    /// Whether that check's record is current.
    pub current: bool,
    /// Claims whose cones hold it, sorted.
    pub claims: Vec<ClaimId>,
    /// Whether every cone was settled, so `claims` is exact. Otherwise a
    /// missing graph can hide claims and a stale one can name claims that
    /// no longer depend on it. Only a certain blocker with no claims is an
    /// open proof nothing relies on.
    pub certain: bool,
}

/// One declaration across every recorded graph that holds it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Merged<'a> {
    /// Its module.
    pub module: &'a LeanModule,
    /// Whether every check that compiled it found it derived.
    pub derived: bool,
    /// Whether any check found it named in the sources it read. A check
    /// that compiles more modules reads more sources, so one mention wins.
    pub mentioned: bool,
    /// What it uses in any graph, itself excluded.
    pub uses: BTreeSet<&'a str>,
}

/// The analyses over one evaluated project.
pub struct Less<'a> {
    evaluator: &'a Evaluator<'a>,
    /// Each Lean check's recorded graph, by declaration name.
    graphs: BTreeMap<EvidenceId, BTreeMap<&'a str, &'a Declaration>>,
    /// Modules a translation regenerates.
    generated: BTreeSet<LeanModule>,
}

impl<'a> Less<'a> {
    /// Indexes the graphs the project's Lean records hold.
    #[must_use]
    pub fn new(evaluator: &'a Evaluator<'a>) -> Self {
        let project = evaluator.project();
        let mut graphs = BTreeMap::new();
        let mut generated = BTreeSet::new();
        for evidence in project.evidence() {
            match &evidence.check {
                // A captured graph counts however empty; a claimed theorem
                // it lacks still leaves the cone ungraphed.
                Check::Lean(_) => {
                    if let Some(graph) = evaluator
                        .record(&evidence.id)
                        .and_then(|record| record.graph.as_ref())
                    {
                        graphs.insert(
                            evidence.id.clone(),
                            graph
                                .iter()
                                .map(|node| (node.name.as_str(), node))
                                .collect(),
                        );
                    }
                }
                Check::Translation(translation) => generated.extend(translation.outputs()),
                Check::Kani(_) => {}
            }
        }
        Self {
            evaluator,
            graphs,
            generated,
        }
    }

    /// Adds to `cone` everything `theorem` reaches in `evidence`'s graph.
    /// The claimed theorem is in the cone whatever the graph says; what it
    /// reaches is known only from a recorded graph, current or flagged.
    fn theorem(&self, evidence: &EvidenceId, theorem: &str, cone: &mut Cone) {
        cone.declarations.insert(theorem.to_owned());
        let Some(graph) = self.graphs.get(evidence) else {
            cone.ungraphed.insert(evidence.clone());
            return;
        };
        if self.evaluator.evidence(evidence).pending() {
            cone.stale.insert(evidence.clone());
        }
        // Breadth first with a visited set: graphs are deep and cyclic.
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::from([theorem]);
        while let Some(name) = queue.pop_front() {
            if !visited.insert(name) {
                continue;
            }
            cone.declarations.insert(name.to_owned());
            // Recorded graphs are closed; a name outside one means the graph
            // does not cover the theorem.
            let Some(node) = graph.get(name) else {
                cone.ungraphed.insert(evidence.clone());
                continue;
            };
            cone.modules.insert(node.module.clone());
            cone.reaches.extend(node.reaches.iter().cloned());
            queue.extend(
                node.uses
                    .iter()
                    .map(String::as_str)
                    .filter(|used| !visited.contains(used)),
            );
        }
    }

    /// The cone of `claim`: its supports, the model claims they carry, and
    /// its premises, followed to the declarations their theorems reach.
    #[must_use]
    pub fn cone(&self, claim: &ClaimId) -> Cone {
        let mut cone = Cone::default();
        let mut queue = VecDeque::from([claim.clone()]);
        while let Some(current) = queue.pop_front() {
            if !cone.claims.insert(current.clone()) {
                continue;
            }
            let Some(declared) = self.evaluator.project().claim(&current) else {
                continue;
            };
            queue.extend(declared.premises.iter().cloned());
            for support in &self.evaluator.claim(&current).supports {
                match support {
                    SupportEval::Checked { evidence, .. } => {
                        cone.evidence.insert(evidence.clone());
                    }
                    SupportEval::ViaModel {
                        claim: model,
                        evidence,
                        ..
                    } => {
                        cone.evidence.extend(evidence.iter().cloned());
                        queue.push_back(model.clone());
                    }
                    SupportEval::Theorem {
                        evidence, theorem, ..
                    } => {
                        cone.evidence.insert(evidence.clone());
                        self.theorem(evidence, theorem.as_str(), &mut cone);
                    }
                }
            }
        }
        cone
    }

    /// Every claim's cone.
    #[must_use]
    pub fn cones(&self) -> BTreeMap<ClaimId, Cone> {
        self.evaluator
            .project()
            .claims()
            .map(|claim| (claim.id.clone(), self.cone(&claim.id)))
            .collect()
    }

    /// Declarations of the recorded graphs that no claim's cone holds, by
    /// module. A declaration two checks compile is listed once, as
    /// [`Less::merged`] reads it.
    ///
    /// # Errors
    ///
    /// Withholds the answer while any recorded graph is stale or a claim
    /// needs a graph no record holds: a declaration that looks unreached
    /// might then be reached.
    pub fn unreached(&self) -> Result<Vec<Unreached>, Withheld> {
        let cones = self.cones();
        if let Some(withheld) = self.withheld(&cones) {
            return Err(withheld);
        }
        let reached: BTreeSet<String> = cones
            .into_values()
            .flat_map(|cone| cone.declarations)
            .collect();
        let mut by_module: BTreeMap<&LeanModule, Vec<(&str, Merged)>> = BTreeMap::new();
        for (name, node) in self.merged() {
            if !reached.contains(name) {
                by_module.entry(node.module).or_default().push((name, node));
            }
        }
        Ok(by_module
            .into_iter()
            .map(|(module, names)| {
                let mut item = Unreached {
                    module: module.clone(),
                    generated: self.generated.contains(module),
                    declarations: Vec::new(),
                    mentioned: Vec::new(),
                    auxiliary: Vec::new(),
                };
                for (name, node) in names {
                    let into = if node.derived {
                        &mut item.auxiliary
                    } else if node.mentioned {
                        &mut item.mentioned
                    } else {
                        &mut item.declarations
                    };
                    into.push(name.to_owned());
                }
                item
            })
            .collect())
    }

    /// Why an answer about the whole graph must wait, given every claim's
    /// cone: a recorded graph is stale, or a claim needs a graph no record
    /// holds. `None` when every graph is recorded and current.
    #[must_use]
    pub fn withheld(&self, cones: &BTreeMap<ClaimId, Cone>) -> Option<Withheld> {
        let mut ungraphed: BTreeSet<&EvidenceId> = BTreeSet::new();
        let mut stale: BTreeSet<&EvidenceId> = self
            .graphs
            .keys()
            .filter(|evidence| self.evaluator.evidence(evidence).pending())
            .collect();
        for cone in cones.values() {
            ungraphed.extend(&cone.ungraphed);
            stale.extend(&cone.stale);
        }
        (!(ungraphed.is_empty() && stale.is_empty())).then(|| Withheld {
            ungraphed: ungraphed.into_iter().cloned().collect(),
            stale: stale.into_iter().cloned().collect(),
        })
    }

    /// Every recorded declaration, merged by name across the checks that
    /// compiled it.
    #[must_use]
    pub fn merged(&self) -> BTreeMap<&'a str, Merged<'a>> {
        let mut merged: BTreeMap<&'a str, Merged<'a>> = BTreeMap::new();
        for node in self
            .graphs
            .values()
            .flat_map(|graph| graph.values().copied())
        {
            let name = node.name.as_str();
            let entry = merged.entry(name).or_insert_with(|| Merged {
                module: &node.module,
                derived: true,
                mentioned: false,
                uses: BTreeSet::new(),
            });
            entry.derived &= node.derived;
            entry.mentioned |= node.mentioned;
            entry.uses.extend(
                node.uses
                    .iter()
                    .map(String::as_str)
                    .filter(|used| *used != name),
            );
        }
        merged
    }

    /// Every declaration that depends on `sorry`, with the claims it holds
    /// back: most claims first, then by name.
    #[must_use]
    pub fn blockers(&self) -> Vec<Blocker> {
        self.blockers_from(&self.cones())
    }

    /// Like [`Self::blockers`], also returning the deduplicated stale or
    /// ungraphed Lean evidence IDs when any blocker is uncertain.
    #[must_use]
    pub fn blockers_with_unsettled(&self) -> (Vec<Blocker>, Vec<EvidenceId>) {
        let cones = self.cones();
        let blockers = self.blockers_from(&cones);
        let unsettled = if blockers.iter().any(|b| !b.certain) {
            cones
                .values()
                .flat_map(|c| c.stale.iter().chain(&c.ungraphed))
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        } else {
            Vec::new()
        };
        (blockers, unsettled)
    }

    fn blockers_from(&self, cones: &BTreeMap<ClaimId, Cone>) -> Vec<Blocker> {
        let certain = cones.values().all(Cone::settled);
        let mut blockers: Vec<Blocker> = self
            .evaluator
            .open_declarations()
            .into_iter()
            .map(|(evidence, declaration, current)| Blocker {
                claims: cones
                    .iter()
                    .filter(|(_, cone)| cone.declarations.contains(&declaration))
                    .map(|(claim, _)| claim.clone())
                    .collect(),
                declaration,
                evidence,
                current,
                certain,
            })
            .collect();
        blockers.sort_by(|a, b| {
            b.claims
                .len()
                .cmp(&a.claims.len())
                .then_with(|| a.declaration.cmp(&b.declaration))
                .then_with(|| a.evidence.cmp(&b.evidence))
        });
        blockers
    }
}

/// Whether a character continues a plain Lean identifier, as merciless reads
/// one: a letter, a digit, `_`, `'`, `!`, or `?`.
fn identifier(char: char) -> bool {
    char.is_alphanumeric() || matches!(char, '_' | '\'' | '!' | '?')
}

/// The words of Lean source: runs of identifier characters, and the text of
/// each `«escaped»` identifier, which may hold any character but `»`. Dotted
/// names fall apart into their components. An escape around a plain
/// identifier adds nothing, so no word is counted twice.
fn words(source: &str) -> impl Iterator<Item = &str> {
    let escaped = source
        .split('«')
        .skip(1)
        .filter_map(|rest| rest.split_once('»').map(|(inside, _)| inside))
        .filter(|inside| !inside.chars().all(identifier));
    source
        .split(|char: char| !identifier(char))
        .chain(escaped)
        .filter(|word| !word.is_empty())
}

/// The identifier words of Lean source; see [`written_in`].
#[must_use]
pub fn source_words(source: &str) -> BTreeSet<&str> {
    words(source).collect()
}

/// Whether a person named the declaration in its module's source: every
/// component of its name is a word of that source. A private name is judged
/// by what follows its `_private.<module>.<n>.` prefix. Lean's derived
/// declarations carry a component the source never spells: `recOn`,
/// `match_1`, `_proof_1`, or the `instReprAtom` a `deriving Repr` makes.
#[must_use]
pub fn written_in(name: &str, words: &BTreeSet<&str>) -> bool {
    let components = name_components(name);
    !components.is_empty() && components.iter().all(|component| words.contains(component))
}

/// The components of a declaration name, after a private prefix. A
/// component Lean prints escaped, as `«helper-name»` or `«a.b»`, is read
/// without its guillemets and may hold dots.
#[must_use]
pub fn name_components(name: &str) -> Vec<&str> {
    let mut components = Vec::new();
    let mut rest = name;
    loop {
        if let Some((inside, after)) = rest
            .strip_prefix('«')
            .and_then(|escaped| escaped.split_once('»'))
        {
            components.push(inside);
            rest = after;
        } else {
            let end = rest.find('.').unwrap_or(rest.len());
            components.push(&rest[..end]);
            rest = &rest[end..];
        }
        match rest.strip_prefix('.') {
            Some(next) => rest = next,
            None if rest.is_empty() => break,
            // Text glued to an escape is no name Lean prints; keep it whole
            // so it matches no word rather than vanishing.
            None => {
                components.push(rest);
                break;
            }
        }
    }
    if components.first() != Some(&"_private") {
        return components;
    }
    let number = components.iter().position(|component| {
        !component.is_empty() && component.bytes().all(|byte| byte.is_ascii_digit())
    });
    number.map_or_else(Vec::new, |index| components[index + 1..].to_vec())
}

/// How often each identifier word occurs in the given sources.
#[must_use]
pub fn word_counts<'s>(sources: impl IntoIterator<Item = &'s str>) -> BTreeMap<&'s str, usize> {
    let mut counts = BTreeMap::new();
    for word in sources.into_iter().flat_map(words) {
        *counts.entry(word).or_insert(0) += 1;
    }
    counts
}

/// Whether the sources name a declaration beyond its definition: the last
/// component of its name occurs more than once. Over-counts, never under:
/// a word in a comment or another namespace counts too, which only keeps a
/// declaration out of the unused list.
#[must_use]
pub fn mentioned_in(name: &str, counts: &BTreeMap<&str, usize>) -> bool {
    name_components(name)
        .last()
        .is_some_and(|last| counts.get(last).copied().unwrap_or(0) > 1)
}

#[cfg(test)]
mod tests;
