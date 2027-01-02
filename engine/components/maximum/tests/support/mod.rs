//! The host grants exactly the capabilities required by the mod under test.

use beowulf::wolves::{MAX_SCAN_BYTES, PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
use lupum::HostPolicy;
use lupum::{Limits, Operation, Rollout};

pub fn rollout<C: Operation<Scratch = ()>>(initial: C::State) -> Rollout<C> {
    rollout_with_limits::<C>(initial, C::manifest().unwrap().limits())
}

pub fn rollout_with_limits<C: Operation<Scratch = ()>>(
    initial: C::State,
    limits: Limits,
) -> Rollout<C> {
    let manifest = C::manifest().unwrap();
    Rollout::trusted_native(manifest.name(), initial, &policy(manifest), limits).unwrap()
}

pub fn policy(manifest: lupum::Manifest) -> HostPolicy {
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("mod-user").unwrap());
    grant.capabilities = manifest.required();
    grant.tool_policy =
        ToolPolicy::allow_only([manifest.name()], manifest.limits().bytes()).unwrap();
    let config = WolfgangConfig {
        max_scan_bytes: MAX_SCAN_BYTES,
        ..WolfgangConfig::strict_preset()
    };
    HostPolicy::new(grant, config).unwrap()
}
