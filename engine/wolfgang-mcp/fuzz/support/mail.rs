//! The mail-server policy of tests/firewall.rs, for targets that drive a whole firewall.

use serde_json::{Value, json};
use wolfgang_mcp::{policy::Policy, roster::definition_digest};

/// The policy under these `limits`, which relays tasks if `tasks`. `strict` pins the `definition`
/// of each of its four tools and blocks on inspection findings; otherwise unpinned definitions are
/// observed and inspection audits.
pub fn policy(
    limits: &Value,
    tasks: bool,
    strict: bool,
    definition: impl Fn(&str) -> Value,
) -> Policy {
    let mut value = json!({
        "server": {
            "name": "mail",
            "emits": {"confidentiality": "internal", "integrity": "trusted"},
            "accepts": {"max_confidentiality": "internal", "min_integrity": "untrusted", "reach": "local"},
            "tasks": tasks
        },
        "sources": ["mail", "web", "ambient"],
        "floor": {"confidentiality": "public", "integrity": "trusted", "sources": []},
        "pinning": "observe",
        "grant": {
            "principal": "agent:fuzz",
            "capabilities": ["tool_invoke", "data_egress"],
            "max_egress_classification": "internal",
            "tool_policy": {"mode": {"mode": "deny_list", "tools": []}, "max_arg_bytes": 4096},
            "budget": {}
        },
        "tools": {
            "read_inbox": {"emits": {"confidentiality": "confidential", "integrity": "trusted"}},
            "fetch_page": {
                "source": "web",
                "emits": {"confidentiality": "public", "integrity": "untrusted"},
                "results": "seal"
            },
            "post_public": {
                "accepts": {"max_confidentiality": "public", "min_integrity": "trusted", "reach": "external"}
            },
            "save_note": {
                "accepts": {"max_confidentiality": "confidential", "min_integrity": "untrusted", "reach": "local"},
                "echoes_arguments": false
            }
        },
        "limits": limits
    });
    if strict {
        value["pinning"] = json!("enforce");
        value["inspection"] = json!({
            "mask_sensitive": true,
            "mask_responses": true,
            "prompt_injection": "block",
            "exploit_scan": "block"
        });
        for name in ["read_inbox", "fetch_page", "post_public", "save_note"] {
            let (_, digest) =
                definition_digest(&definition(name)).expect("a named definition has a digest");
            value["tools"][name]["pin"] = json!(digest.to_string());
        }
    }
    let bytes = serde_json::to_vec(&value).expect("a policy serializes");
    Policy::from_json(&bytes).expect("the fuzz policy compiles")
}
