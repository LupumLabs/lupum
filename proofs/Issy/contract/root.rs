#![cfg_attr(issy_verify, feature(register_tool))]
#![cfg_attr(issy_verify, register_tool(charon))]

#[issy::post(|returned|
    returned == old(target) && target == if enabled { requested } else { old(target) }
)]
pub fn replace_selected(enabled: bool, requested: bool, target: &mut bool) -> bool {
    let previous = *target;
    if enabled {
        *target = requested;
    }
    previous
}

#[test]
fn selected_state() {
    for enabled in [false, true] {
        for requested in [false, true] {
            for before in [false, true] {
                let mut target = before;
                assert_eq!(replace_selected(enabled, requested, &mut target), before);
                assert_eq!(target, if enabled { requested } else { before });
            }
        }
    }
}
