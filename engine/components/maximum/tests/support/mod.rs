//! The host grants exactly the capabilities required by the mod under test.

use lupum::beowulf::PolicyEnforcer;
use lupum::wolves::{MAX_SCAN_BYTES, PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
use lupum::{Component, Limits, Rollout};

pub fn rollout<C: Component>(initial: C::State) -> Rollout<C> {
    rollout_with_limits::<C>(initial, C::manifest().unwrap().limits())
}

pub fn rollout_with_limits<C: Component>(initial: C::State, limits: Limits) -> Rollout<C> {
    let manifest = C::manifest().unwrap();
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("mod-user").unwrap());
    grant.capabilities = manifest.required();
    grant.tool_policy =
        ToolPolicy::allow_only([manifest.name()], manifest.limits().bytes()).unwrap();
    let config = WolfgangConfig {
        max_scan_bytes: MAX_SCAN_BYTES,
        ..WolfgangConfig::strict_preset()
    };
    let host = PolicyEnforcer::new(grant, config).unwrap();
    Rollout::trusted_native(manifest.name(), initial, &host, limits).unwrap()
}
