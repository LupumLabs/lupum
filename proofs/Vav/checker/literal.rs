pub open spec fn whitespace(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==>
        (#[trigger] s[i] == 32 || s[i] == 9 || s[i] == 10 || s[i] == 13)
}

pub open spec fn literal_encoding(bytes: Seq<u8>, value: bool) -> bool {
    exists|a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>, e: Seq<u8>|
        whitespace(a) && whitespace(b) && whitespace(c) && whitespace(d) && whitespace(e)
        && c.len() > 0
        && bytes == a + seq![40u8] + b + seq![108u8, 105u8, 116u8] + c
            + (if value { seq![116u8, 114u8, 117u8, 101u8] }
                else { seq![102u8, 97u8, 108u8, 115u8, 101u8] })
            + d + seq![41u8] + e
}

fn bounded_literal(value: bool, candidate: &[u8]) -> (accepted: bool)
    requires candidate.len() <= 64,
    ensures accepted ==> literal_encoding(candidate@, value),
{
    check::validate(&core::Term::Literal(value), 0, 0, candidate).is_ok()
}
