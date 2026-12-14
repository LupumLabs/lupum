//! Finite retry schedule retaining the final borrowed owner.

use super::release::borrowed::{Borrowed, ReleaseResource};
use super::runtime::{Finish, Retiring, Runtime};

/// Each replacement permits one further attempt after a retryable return.
/// The retained capability must admit each supplied replacement.
pub fn finish_scheduled<'a, 'id, S, X: ReleaseResource<u32>>(
    mut owner: Retiring<'id, S, Borrowed<'a, u32, X>>,
    runtime: &mut Runtime<'id>,
    replacements: &[u32],
) -> Finish<'id, S, Borrowed<'a, u32, X>> {
    let mut next = 0;
    loop {
        match owner.try_finish_resource(runtime) {
            Finish::Retryable(mut remaining) => {
                if next == replacements.len() {
                    return Finish::Retryable(remaining);
                }
                *remaining.resource_mut() = replacements[next];
                next += 1;
                owner = remaining;
            }
            other => return other,
        }
    }
}
