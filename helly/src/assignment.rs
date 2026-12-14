/// One immutable assignment constraint.
pub struct Binding<K, V> {
    key: K,
    value: V,
}

impl<K, V> Binding<K, V> {
    /// Constrains `key` to `value`; collection consistency is checked separately.
    pub const fn new(key: K, value: V) -> Self {
        Self { key, value }
    }

    /// The identity constrained by this binding.
    pub const fn key(&self) -> &K {
        &self.key
    }

    /// The required value.
    pub const fn value(&self) -> &V {
        &self.value
    }
}

/// Agreement of the exact borrowed family, under its `Eq` implementations.
///
/// Keys and values must obey the `Eq` laws and retain their equality behavior
/// throughout this borrow. Interior mutation or stateful equality can invalidate
/// the logical certificate; no memory-safety guarantee depends on this contract.
pub struct Agreement<'a, K, V> {
    bindings: &'a [Binding<K, V>],
}

impl<'a, K, V> Agreement<'a, K, V> {
    /// The complete subject whose overlapping assignments agree.
    pub const fn bindings(&self) -> &'a [Binding<K, V>] {
        self.bindings
    }
}

/// Two positions in the checked family with equal keys and unequal values.
///
/// The equality-stability contract of [`Agreement`] applies here too.
pub struct Conflict<'a, K, V> {
    bindings: &'a [Binding<K, V>],
    left: usize,
    right: usize,
}

impl<'a, K, V> Conflict<'a, K, V> {
    /// The subject containing both conflicting bindings.
    pub const fn bindings(&self) -> &'a [Binding<K, V>] {
        self.bindings
    }

    /// Zero-based positions, with the left position strictly before the right.
    pub const fn positions(&self) -> (usize, usize) {
        (self.left, self.right)
    }
}

/// Logical success, a concrete obstruction, or an inconclusive resource refusal.
pub enum Outcome<'a, K, V> {
    /// Every pair agrees on overlapping keys.
    Agreement(Agreement<'a, K, V>),
    /// The first conflicting pair in lexicographic position order.
    Conflict(Conflict<'a, K, V>),
    /// Another pair remained when the inspection allowance was exhausted.
    Exhausted,
}

/// A check result with its exact unspent pair-inspection allowance.
#[must_use]
pub struct Report<'a, K, V> {
    /// Evidence or a resource refusal.
    pub outcome: Outcome<'a, K, V>,
    /// One unit is spent before each inspected pair, including a conflicting pair.
    pub remaining: usize,
}

/// Checks all pairs in lexicographic position order without allocation.
///
/// A budget of `n * (n - 1) / 2` inspections suffices for `n` bindings when that
/// number is representable. The implementation never computes that product.
/// Empty and singleton families succeed without spending any allowance.
///
/// The budget bounds pair inspections, not the cost or termination of arbitrary
/// `Eq` implementations. Keys and values must satisfy [`Agreement`]'s contract.
/// Use domain-tagged keys and validate the consumer's scope before combining
/// independently scoped assignments. The returned evidence authorizes no effects.
pub fn check<K: Eq, V: Eq>(bindings: &[Binding<K, V>], budget: usize) -> Report<'_, K, V> {
    let (decision, remaining) = scan(bindings, budget);
    let outcome = match decision {
        Decision::Agreement => Outcome::Agreement(Agreement { bindings }),
        Decision::Conflict { left, right } => Outcome::Conflict(Conflict {
            bindings,
            left,
            right,
        }),
        Decision::Exhausted => Outcome::Exhausted,
    };
    Report { outcome, remaining }
}

enum Decision {
    Agreement,
    Conflict { left: usize, right: usize },
    Exhausted,
}

fn scan<K: Eq, V: Eq>(bindings: &[Binding<K, V>], mut budget: usize) -> (Decision, usize) {
    let mut left = 0;
    let mut right = 1;
    while left < bindings.len() {
        if right >= bindings.len() {
            left += 1;
            right = left.saturating_add(1);
        } else {
            if budget == 0 {
                return (Decision::Exhausted, 0);
            }
            budget -= 1;
            if bindings[left].key == bindings[right].key
                && bindings[left].value != bindings[right].value
            {
                return (Decision::Conflict { left, right }, budget);
            }
            right += 1;
        }
    }
    (Decision::Agreement, budget)
}
