//! Exhaustive search for the RunKoszul finite deletion relaxations.
//!
//! At each node, choose an uncovered target and branch on every viable
//! nonempty representative submask in ascending order. A representative takes
//! the lowest names in each class of equally weighted, interchangeable names.
//! A refutation lists its target indices in preorder. The Lean checker
//! independently reconstructs the children of each recorded target.
//!
//! The private producers choose inputs whose dense mask tables, target
//! candidate lists, and recursive paths fit their resources. Construction
//! holds a residue and a viability entry per mask, and search holds a
//! viability table at each active depth.

use std::fmt;

pub(super) type Mask = usize;

const WEIGHT_MODULUS: u8 = 6;

fn mask_width<const MASK_COUNT: usize>(weight_count: usize) -> u32 {
    // Compare exponents without shifting by a potentially unrepresentable width.
    let width = MASK_COUNT.trailing_zeros();
    assert!(
        MASK_COUNT.is_power_of_two() && width as usize == weight_count,
        "mask count must equal 2^width for the given weights"
    );
    width
}

fn target_count(width: u32, target_size: u32) -> usize {
    if target_size > width {
        return 0;
    }
    let size = target_size.min(width - target_size);
    let mut count = 1;
    for picked in 1..=size {
        // Each preceding count fits the index capacity and width is less than usize::BITS.
        count = count * (width - picked + 1) / picked;
        assert!(
            count <= u32::from(u16::MAX) + 1,
            "target count exceeds the 16-bit index capacity"
        );
    }
    count as usize
}

pub(super) fn allowed_masks<const MASK_COUNT: usize>(weights: &[u8]) -> Vec<bool> {
    mask_width::<MASK_COUNT>(weights.len());
    let mut sums = vec![0; MASK_COUNT];
    let mut allowed = vec![true; MASK_COUNT];
    for mask in 1..MASK_COUNT {
        let first_bit = mask.trailing_zeros() as usize;
        let smaller = mask & (mask - 1);
        let weight = weights[first_bit] % WEIGHT_MODULUS;
        let sum = (sums[smaller] + weight) % WEIGHT_MODULUS;
        sums[mask] = sum;
        allowed[mask] = (1..=4).contains(&sum);
    }
    allowed
}

struct Target {
    mask: Mask,
    candidates: Vec<Mask>,
}

impl Target {
    fn branches<'a>(
        &'a self,
        viable: &'a [bool],
        classes: &'a [Mask],
    ) -> impl Iterator<Item = Mask> + 'a {
        self.candidates.iter().copied().filter(move |&deletion| {
            viable[deletion]
                && classes.iter().all(|&class| {
                    let in_target = class & self.mask;
                    let kept = in_target & !deletion;
                    let removed = in_target & deletion;
                    removed == 0 || kept == 0 || removed.ilog2() < kept.trailing_zeros()
                })
        })
    }
}

pub(super) struct Problem<const MASK_COUNT: usize> {
    allowed: Vec<bool>,
    targets: Vec<Target>,
    weight_classes: Vec<Mask>,
}

impl<const MASK_COUNT: usize> Problem<MASK_COUNT> {
    pub(super) fn new(weights: &[u8], target_size: u32) -> Self {
        let width = mask_width::<MASK_COUNT>(weights.len());
        let count = target_count(width, target_size);
        let allowed = allowed_masks::<MASK_COUNT>(weights);
        let mut targets = Vec::with_capacity(count);
        for mask in (0..MASK_COUNT).filter(|mask| mask.count_ones() == target_size) {
            let mut candidates = Vec::new();
            let mut submask = mask;
            while submask != 0 {
                if allowed[submask] {
                    candidates.push(submask);
                }
                submask = (submask - 1) & mask;
            }
            candidates.reverse();
            targets.push(Target { mask, candidates });
        }
        let mut classes = [0; WEIGHT_MODULUS as usize];
        for (index, &weight) in weights.iter().enumerate() {
            classes[usize::from(weight % WEIGHT_MODULUS)] |= 1 << index;
        }
        let weight_classes = classes.into_iter().filter(|&class| class != 0).collect();
        Self {
            allowed,
            targets,
            weight_classes,
        }
    }

    /// Choose targets by fewest representative branches, then lowest priority score.
    /// The priority receives the target index, branch count, initial candidates, and
    /// current viability table, including at dead ends.
    pub(super) fn refute(
        &self,
        node_limit: usize,
        priority: impl Fn(usize, usize, &[Mask], &[bool]) -> usize,
    ) -> Result<Vec<u16>, RefutationError> {
        let mut decisions = Vec::new();
        let mut generators = Vec::new();
        let uncovered = (0..self.targets.len()).collect::<Vec<_>>();
        self.visit(
            &self.allowed,
            &uncovered,
            &self.weight_classes,
            &mut generators,
            &mut decisions,
            node_limit,
            &priority,
        )?;
        Ok(decisions)
    }

    fn choose_target(
        &self,
        viable: &[bool],
        uncovered: &[usize],
        classes: &[Mask],
        priority: &impl Fn(usize, usize, &[Mask], &[bool]) -> usize,
    ) -> Option<usize> {
        let mut best = None;
        for &index in uncovered {
            let target = &self.targets[index];
            // Stop counting when this target can no longer match the best.
            let cutoff = best.map_or(usize::MAX, |(_, (count, _))| count + 1);
            let count = target.branches(viable, classes).take(cutoff).count();
            if count == cutoff {
                continue;
            }
            let score = (count, priority(index, count, &target.candidates, viable));
            if best.is_none_or(|(_, previous)| score < previous) {
                best = Some((index, score));
            }
        }
        best.map(|(index, _)| index)
    }

    fn visit(
        &self,
        viable: &[bool],
        uncovered: &[usize],
        classes: &[Mask],
        generators: &mut Vec<Mask>,
        decisions: &mut Vec<u16>,
        node_limit: usize,
        priority: &impl Fn(usize, usize, &[Mask], &[bool]) -> usize,
    ) -> Result<(), RefutationError> {
        let Some(index) = self.choose_target(viable, uncovered, classes, priority) else {
            return Err(RefutationError::Completion(generators.clone()));
        };
        if decisions.len() == node_limit {
            return Err(RefutationError::NodeLimit(node_limit));
        }
        decisions.push(u16::try_from(index).expect("target index fits in a decision"));

        let mut child_viable = Vec::new();
        for deletion in self.targets[index].branches(viable, classes) {
            // With family F, adjoining d gives F ∪ {f | d : f ∈ F}.
            // The new members cover exactly the targets containing d, since 0 ∈ F.
            let child_uncovered = uncovered
                .iter()
                .copied()
                .filter(|&other| self.targets[other].mask & deletion != deletion)
                .collect::<Vec<_>>();
            // A further c is viable iff all f | c and all f | d | c are allowed.
            child_viable.clear();
            child_viable
                .extend((0..MASK_COUNT).map(|mask| viable[mask] && viable[mask | deletion]));
            // Names in a class have equal weights and agree in all selected
            // deletions. Refine by membership in the newly selected deletion.
            let child_classes = classes
                .iter()
                .flat_map(|&class| [class & deletion, class & !deletion])
                .filter(|&class| class != 0)
                .collect::<Vec<_>>();
            generators.push(deletion);
            self.visit(
                &child_viable,
                &child_uncovered,
                &child_classes,
                generators,
                decisions,
                node_limit,
                priority,
            )?;
            generators.pop();
        }
        Ok(())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum RefutationError {
    Completion(Vec<Mask>),
    NodeLimit(usize),
}

impl fmt::Display for RefutationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Completion(generators) => write!(
                formatter,
                "found a covering allowed family generated by masks {generators:?}"
            ),
            Self::NodeLimit(limit) => write!(formatter, "exhausted the {limit}-node limit"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MASK_COUNT: usize = 1 << 10;

    fn first(index: usize, _: usize, _: &[Mask], _: &[bool]) -> usize {
        index
    }

    #[test]
    #[should_panic(expected = "mask count must equal 2^width for the given weights")]
    fn rejects_width_equal_to_machine_word() {
        let _ = Problem::<1>::new(&[0; usize::BITS as usize], 1);
    }

    #[test]
    #[should_panic(expected = "mask count must equal 2^width for the given weights")]
    fn rejects_non_power_of_two_mask_count() {
        let _ = Problem::<3>::new(&[], 0);
    }

    #[test]
    #[should_panic(expected = "target count exceeds the 16-bit index capacity")]
    fn rejects_excess_targets_before_allocating_mask_tables() {
        // A mask table would exceed Vec's allocation limit at this width.
        const WIDTH: usize = usize::BITS as usize - 1;
        let _ = Problem::<{ 1 << WIDTH }>::new(&[2; WIDTH], 9);
    }

    #[test]
    fn wider_search_builds_child_viability_on_a_small_stack() {
        const WIDTH: usize = 20;
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let problem = Problem::<{ 1 << WIDTH }>::new(&[3; WIDTH], 1);
                assert_eq!(problem.refute(2, first), Ok(vec![0, 1]));
            })
            .expect("start the small-stack search")
            .join()
            .expect("complete the small-stack search");
    }

    #[test]
    fn mask_sums_reduce_weights_before_adding() {
        assert_eq!(allowed_masks::<4>(&[u8::MAX, 3]), [true, true, true, false]);
    }

    #[test]
    fn symmetry_classes_group_equal_residue_weights() {
        let problem = Problem::<8>::new(&[6, u8::MAX, 3], 2);
        // The two residue-three names are interchangeable, so target 2 has one branch.
        assert_eq!(problem.refute(2, first), Ok(vec![2, 1]));
    }

    #[test]
    fn dead_end_and_budget_exhaustion_are_distinct() {
        let problem = Problem::<MASK_COUNT>::new(&[0; 10], 6);
        assert_eq!(problem.targets.len(), 210);
        assert_eq!(problem.refute(1, first), Ok(vec![0]));
        assert_eq!(problem.refute(0, first), Err(RefutationError::NodeLimit(0)));
    }

    #[test]
    fn caller_priority_breaks_ties_between_dead_ends() {
        let problem = Problem::<4>::new(&[0, 0], 1);
        assert_eq!(problem.refute(1, |index, _, _, _| 1 - index), Ok(vec![1]));
    }

    #[test]
    fn empty_target_is_an_immediate_refutation() {
        let problem = Problem::<MASK_COUNT>::new(&[1; 10], 0);
        assert_eq!(problem.refute(1, first), Ok(vec![0]));
    }

    #[test]
    fn a_covered_target_cannot_be_written_as_a_refutation_leaf() {
        let mut problem = Problem::<MASK_COUNT>::new(&[1; 10], 6);
        problem.targets.truncate(1);
        assert_eq!(
            problem.refute(1, first),
            Err(RefutationError::Completion(vec![1]))
        );
    }

    #[test]
    fn branch_order_uses_the_lowest_available_names_in_each_class() {
        let target = Target {
            mask: 0b1110,
            candidates: vec![2, 4, 6, 8, 10, 12, 14],
        };
        let viable = [true; MASK_COUNT];
        let classes = [0b1011, 0b0100];
        assert_eq!(
            target.branches(&viable, &classes).collect::<Vec<_>>(),
            [2, 4, 6, 10, 14]
        );
        let split = [0b0011, 0b1000, 0b0100];
        assert_eq!(
            target.branches(&viable, &split).collect::<Vec<_>>(),
            target.candidates
        );
    }
}
