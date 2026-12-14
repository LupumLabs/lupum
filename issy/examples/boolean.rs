//! A definition and a scoped term compiled through the public frontend.

use issy::issy;

issy! {
    definition allowed (enabled :: bool) (ready :: bool) where
        if enabled then ready else False
}

fn main() {
    for enabled in [false, true] {
        for ready in [false, true] {
            let result = issy! { term if enabled then ready else False };
            assert_eq!(result, allowed(enabled, ready));
            println!("enabled={enabled}, ready={ready}: allowed={result}");
        }
    }
}
