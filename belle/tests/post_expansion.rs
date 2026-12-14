//! Exact `issy::post` expansions.
//!
//! `text` is the complete `TokenStream::to_string()` of the expansion, with no
//! normalization. `spans` lists the inserted verification statement's tokens
//! that reuse a source span, as `token@offset`; generated tokens have empty
//! ranges in the proc-macro2 fallback and are omitted. Offsets are relative to
//! each parsed string, so the Isar `start:end` prefix is deterministic.
#![cfg(feature = "frontend")]

use proc_macro2::{TokenStream, TokenTree};

struct Case {
    label: &'static str,
    attribute: &'static str,
    item: &'static str,
    text: &'static str,
    spans: &'static str,
}

const CASES: &[Case] = &[
    Case {
        label: "closure, Boolean pure",
        attribute: "|returned| returned == old(value) && !value",
        item: "fn identity(value: bool) -> bool { value }",
        text: r#"fn identity (value : bool) -> bool { # [cfg (issy_verify)] { # [charon :: postcondition] fn issy_postcondition (__issy_entry_0 : bool , __issy_returned : bool ,) -> bool { ((__issy_returned) == (__issy_entry_0)) && (! (__issy_entry_0)) } } { value } }"#,
        spans: "bool@19 bool@28 =@20 =@21 &@34 &@35",
    },
    Case {
        label: "closure, Boolean cell, Result<bool, bool>",
        attribute: "|outcome| match outcome {
            Ok(value) => value == old(cell) && !reject && cell == requested,
            Err(error) => error == old(cell) && reject && cell == requested,
        }",
        item: "fn checked_update(reject: bool, requested: bool, cell: &mut bool) -> Result<bool, bool> {
            let before = *cell;
            *cell = requested;
            if reject { Err(before) } else { Ok(before) }
        }",
        text: r#"fn checked_update (reject : bool , requested : bool , cell : & mut bool) -> Result < bool , bool > { # [cfg (issy_verify)] { # [charon :: postcondition] fn issy_postcondition (__issy_entry_0 : bool , __issy_entry_1 : bool , __issy_entry_2 : bool , __issy_returned : Result < bool , bool > , __issy_final : bool ,) -> bool { match __issy_returned { Result :: Ok (__issy_payload) => { (((__issy_payload) == (__issy_entry_2)) && (! (__issy_entry_0))) && ((__issy_final) == (__issy_entry_1)) } , Result :: Err (__issy_payload) => { (((__issy_payload) == (__issy_entry_2)) && (__issy_entry_0)) && ((__issy_final) == (__issy_entry_1)) } } } } { let before = * cell ; * cell = requested ; if reject { Err (before) } else { Ok (before) } } }"#,
        spans: "bool@26 bool@43 bool@60 Result@69 <@75 bool@76 ,@80 bool@82 >@86 bool@60 Result@69 Ok@38 =@57 =@58 &@70 &@71 &@81 &@82 =@89 =@90 Result@69 Err@115 =@135 =@136 &@148 &@149 &@158 &@159 =@166 =@167",
    },
    Case {
        label: "closure, Boolean cell, bool",
        attribute: "|returned| if !enabled { returned != target } else { (target || returned) }",
        item: "fn replace(enabled: bool, target: &mut bool) -> bool {
            let previous = *target;
            *target = enabled;
            previous
        }",
        text: r#"fn replace (enabled : bool , target : & mut bool) -> bool { # [cfg (issy_verify)] { # [charon :: postcondition] fn issy_postcondition (__issy_entry_0 : bool , __issy_entry_1 : bool , __issy_returned : bool , __issy_final : bool ,) -> bool { if ! (__issy_entry_0) { (__issy_returned) != (__issy_final) } else { ((__issy_final) || (__issy_returned)) } } } { let previous = * target ; * target = enabled ; previous } }"#,
        spans: "bool@20 bool@39 bool@48 bool@39 !@34 =@35 |@61 |@62",
    },
    Case {
        label: "closure, raw and non-ASCII names, qualified types",
        attribute: "|résultat| résultat == old(r#type) && r#type == café",
        item: "pub fn replace(café: bool, r#type: &mut ::core::primitive::bool) -> bool {
            let old = *r#type;
            *r#type = café;
            old
        }",
        text: r#"pub fn replace (café : bool , r#type : & mut :: core :: primitive :: bool) -> bool { # [cfg (issy_verify)] { # [charon :: postcondition] fn issy_postcondition (__issy_entry_0 : bool , __issy_entry_1 : :: core :: primitive :: bool , __issy_returned : bool , __issy_final : :: core :: primitive :: bool ,) -> bool { ((__issy_returned) == (__issy_entry_1)) && ((__issy_final) == (__issy_entry_0)) } } { let old = * r#type ; * r#type = café ; old } }"#,
        spans: "bool@22 :@41 :@42 core@43 :@47 :@48 primitive@49 :@58 :@59 bool@60 bool@69 :@41 :@42 core@43 :@47 :@48 primitive@49 :@58 :@59 bool@60 =@22 =@23 &@37 &@38 =@47 =@48",
    },
    Case {
        label: "closure, Boolean pure, qualified Result",
        attribute: "|r| match r { Err(e) => { e }, Ok(v) => v != flag }",
        item: "fn check(flag: bool) -> ::core::result::Result<bool, bool> { Ok(!flag) }",
        text: r#"fn check (flag : bool) -> :: core :: result :: Result < bool , bool > { # [cfg (issy_verify)] { # [charon :: postcondition] fn issy_postcondition (__issy_entry_0 : bool , __issy_returned : :: core :: result :: Result < bool , bool > ,) -> bool { match __issy_returned { :: core :: result :: Result :: Err (__issy_payload) => { __issy_payload } , :: core :: result :: Result :: Ok (__issy_payload) => { (__issy_payload) != (__issy_entry_0) } } } } { Ok (! flag) } }"#,
        spans: "bool@15 :@24 :@25 core@26 :@30 :@31 result@32 :@38 :@39 Result@40 <@46 bool@47 ,@51 bool@53 >@57 :@24 :@25 core@26 :@30 :@31 result@32 :@38 :@39 Result@40 Err@14 :@24 :@25 core@26 :@30 :@31 result@32 :@38 :@39 Result@40 Ok@31 !@42 =@43",
    },
    Case {
        label: "Isar, Boolean cell",
        attribute: r#"r"lemma replace: \<open>returned = entry_cell \<and> final_cell = entry_requested\<close>""#,
        item: "fn replace(requested: bool, cell: &mut bool) -> bool {
            let before = *cell;
            *cell = requested;
            before
        }",
        text: r#"fn replace (requested : bool , cell : & mut bool) -> bool { # [cfg (issy_verify)] { # [charon :: postcondition] # [charon :: issy :: isar_v2 ("0:90:6c656d6d61207265706c6163653a205c3c6f70656e3e72657475726e6564203d20656e7472795f63656c6c205c3c616e643e2066696e616c5f63656c6c203d20656e7472795f7265717565737465645c3c636c6f73653e")] fn issy_postcondition (__issy_entry_0 : bool , __issy_entry_1 : bool , __issy_returned : bool , __issy_final : bool ,) -> bool { true } } { let before = * cell ; * cell = requested ; before } }"#,
        spans: "#@0 Bracket@0 cfg@0 Parenthesis@0 issy_verify@0 Brace@0 #@0 Bracket@0 charon@0 :@0 :@0 postcondition@0 literal@0 fn@0 issy_postcondition@0 Parenthesis@0 :@0 bool@22 ,@0 :@0 bool@39 ,@0 :@0 bool@48 ,@0 :@0 bool@39 ,@0 -@0 >@0 bool@0 Brace@0",
    },
    Case {
        label: "Isar, u32 cell, Result<u32, u32>",
        attribute: r###"r#"lemma replace: "(returned, final_target) =
  (if entry_allowed then (Inl entry_target, entry_requested)
   else (Inr entry_target, entry_target))"
proof -
  from execution show ?thesis by auto
qed"#"###,
        item: "pub fn try_replace(target: &mut u32, requested: u32, allowed: bool) -> Result<u32, u32> {
            let previous = *target;
            if allowed {
                *target = requested;
                Ok(previous)
            } else {
                Err(previous)
            }
        }",
        text: r#"pub fn try_replace (target : & mut u32 , requested : u32 , allowed : bool) -> Result < u32 , u32 > { # [cfg (issy_verify)] { # [charon :: postcondition] # [charon :: issy :: isar_v2 ("0:201:6c656d6d61207265706c6163653a20222872657475726e65642c2066696e616c5f74617267657429203d0a202028696620656e7472795f616c6c6f776564207468656e2028496e6c20656e7472795f7461726765742c20656e7472795f726571756573746564290a202020656c73652028496e7220656e7472795f7461726765742c20656e7472795f7461726765742929220a70726f6f66202d0a202066726f6d20657865637574696f6e2073686f77203f746865736973206279206175746f0a716564")] fn issy_postcondition (__issy_entry_0 : u32 , __issy_entry_1 : u32 , __issy_entry_2 : bool , __issy_returned : Result < u32 , u32 > , __issy_final : u32 ,) -> bool { true } } { let previous = * target ; if allowed { * target = requested ; Ok (previous) } else { Err (previous) } } }"#,
        spans: "#@0 Bracket@0 cfg@0 Parenthesis@0 issy_verify@0 Brace@0 #@0 Bracket@0 charon@0 :@0 :@0 postcondition@0 literal@0 fn@0 issy_postcondition@0 Parenthesis@0 :@0 u32@32 ,@0 :@0 u32@48 ,@0 :@0 bool@62 ,@0 :@0 Result@71 <@77 u32@78 ,@81 u32@83 >@86 ,@0 :@0 u32@32 ,@0 -@0 >@0 bool@0 Brace@0",
    },
    Case {
        label: "Isar, lifecycle outcome, named and Option<u32> entries",
        attribute: r###"r#"lemma dispatch_decision: "returned = (if entry_slot = Slot.Active entry_notification then (if entry_owner = Some entry_notification then Decision.Ready else Decision.NeedsOwner) else Decision.Stale)""#"###,
        item: "pub fn dispatch(slot: Slot, notification: u32, owner: Option<u32>) -> Decision {
            match slot {
                Slot::Active(current) if current == notification => match owner {
                    Some(present) if present == current => Decision::Ready,
                    _ => Decision::NeedsOwner,
                },
                _ => Decision::Stale,
            }
        }",
        text: r#"pub fn dispatch (slot : Slot , notification : u32 , owner : Option < u32 >) -> Decision { # [cfg (issy_verify)] { # [charon :: postcondition] # [charon :: issy :: isar_v2 ("0:204:6c656d6d612064697370617463685f6465636973696f6e3a202272657475726e6564203d2028696620656e7472795f736c6f74203d20536c6f742e41637469766520656e7472795f6e6f74696669636174696f6e207468656e2028696620656e7472795f6f776e6572203d20536f6d6520656e7472795f6e6f74696669636174696f6e207468656e204465636973696f6e2e526561647920656c7365204465636973696f6e2e4e656564734f776e65722920656c7365204465636973696f6e2e5374616c652922")] fn issy_postcondition (__issy_entry_0 : Slot , __issy_entry_1 : u32 , __issy_entry_2 : Option < u32 > , __issy_returned : Decision ,) -> bool { true } } { match slot { Slot :: Active (current) if current == notification => match owner { Some (present) if present == current => Decision :: Ready , _ => Decision :: NeedsOwner , } , _ => Decision :: Stale , } } }"#,
        spans: "#@0 Bracket@0 cfg@0 Parenthesis@0 issy_verify@0 Brace@0 #@0 Bracket@0 charon@0 :@0 :@0 postcondition@0 literal@0 fn@0 issy_postcondition@0 Parenthesis@0 :@0 Slot@22 ,@0 :@0 u32@42 ,@0 :@0 Option@54 <@60 u32@61 >@64 ,@0 :@0 Decision@70 ,@0 -@0 >@0 bool@0 Brace@0",
    },
    Case {
        label: "Isar, two u32 cells, Result<u32, u32>",
        attribute: r###"r#"lemma exchange: "(returned, final_left, final_right) =
  (if entry_allowed then (Inl entry_left, entry_right, entry_left)
   else (Inr entry_left, entry_left, entry_right))"
proof -
  from execution show ?thesis by auto
qed"#"###,
        item: "pub fn try_exchange(left: &mut u32, right: &mut u32, allowed: bool) -> Result<u32, u32> {
            let previous = *left;
            if allowed {
                *left = *right;
                *right = previous;
                Ok(previous)
            } else {
                Err(previous)
            }
        }",
        text: r#"pub fn try_exchange (left : & mut u32 , right : & mut u32 , allowed : bool) -> Result < u32 , u32 > { # [cfg (issy_verify)] { # [charon :: postcondition] # [charon :: issy :: isar_v2 ("0:228:6c656d6d612065786368616e67653a20222872657475726e65642c2066696e616c5f6c6566742c2066696e616c5f726967687429203d0a202028696620656e7472795f616c6c6f776564207468656e2028496e6c20656e7472795f6c6566742c20656e7472795f72696768742c20656e7472795f6c656674290a202020656c73652028496e7220656e7472795f6c6566742c20656e7472795f6c6566742c20656e7472795f72696768742929220a70726f6f66202d0a202066726f6d20657865637574696f6e2073686f77203f746865736973206279206175746f0a716564")] fn issy_postcondition (__issy_entry_0 : u32 , __issy_entry_1 : u32 , __issy_entry_2 : bool , __issy_returned : Result < u32 , u32 > , __issy_final : u32 , __issy_final_1 : u32 ,) -> bool { true } } { let previous = * left ; if allowed { * left = * right ; * right = previous ; Ok (previous) } else { Err (previous) } } }"#,
        spans: "#@0 Bracket@0 cfg@0 Parenthesis@0 issy_verify@0 Brace@0 #@0 Bracket@0 charon@0 :@0 :@0 postcondition@0 literal@0 fn@0 issy_postcondition@0 Parenthesis@0 :@0 u32@31 ,@0 :@0 u32@48 ,@0 :@0 bool@62 ,@0 :@0 Result@71 <@77 u32@78 ,@81 u32@83 >@86 ,@0 :@0 u32@31 ,@0 :@0 u32@48 ,@0 -@0 >@0 bool@0 Brace@0",
    },
];

fn sourced(tokens: TokenStream, located: &mut Vec<String>) {
    for tree in tokens {
        let range = tree.span().byte_range();
        match tree {
            TokenTree::Group(group) => {
                let open = group.span_open().byte_range();
                if !open.is_empty() {
                    located.push(format!("{:?}@{}", group.delimiter(), open.start));
                }
                sourced(group.stream(), located);
            }
            _ if range.is_empty() => {}
            TokenTree::Literal(_) => located.push(format!("literal@{}", range.start)),
            leaf => located.push(format!("{leaf}@{}", range.start)),
        }
    }
}

#[test]
fn accepted_expansions_are_byte_identical() {
    let mut drift = Vec::new();
    for case in CASES {
        let tokens = belle::frontend::expand_post(
            case.attribute.parse().unwrap(),
            case.item.parse().unwrap(),
        )
        .unwrap();
        let text = tokens.to_string();
        let function: syn::ItemFn = syn::parse2(tokens).unwrap();
        let mut located = Vec::new();
        sourced(
            quote::ToTokens::to_token_stream(&function.block.stmts[0]),
            &mut located,
        );
        let spans = located.join(" ");
        if text != case.text {
            drift.push(format!("{} text:\n{text}", case.label));
        }
        if spans != case.spans {
            drift.push(format!("{} spans:\n{spans}", case.label));
        }
    }
    assert!(drift.is_empty(), "{}", drift.join("\n\n"));
}

fn names_core(tokens: TokenStream) -> bool {
    tokens.into_iter().any(|tree| match tree {
        TokenTree::Group(group) => names_core(group.stream()),
        TokenTree::Ident(ident) => ident == "core",
        _ => false,
    })
}

// The expansion writes no `::core` path; a `core` in it comes from the source.
#[test]
fn expansions_name_core_only_where_the_source_does() {
    let mut free = 0;
    for case in CASES {
        let item: TokenStream = case.item.parse().unwrap();
        let tokens =
            belle::frontend::expand_post(case.attribute.parse().unwrap(), item.clone()).unwrap();
        assert_eq!(names_core(tokens), names_core(item), "{}", case.label);
        free += usize::from(!case.item.contains("core"));
    }
    assert_eq!(free, 7);
}
