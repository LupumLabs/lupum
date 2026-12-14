//! Direct-source contact for Boolean certificate framing.

#![allow(dead_code)]

#[path = "../../../belle/src/certificate.rs"]
mod certificate;

fn decode_candidate(bytes: &[u8]) -> Result<certificate::Candidate<'_>, certificate::DecodeError> {
    certificate::decode(bytes)
}

fn candidate_arity(candidate: certificate::Candidate<'_>) -> usize {
    candidate.arity()
}

fn candidate_quotation(candidate: certificate::Candidate<'_>) -> &[u8] {
    candidate.quotation()
}

fn candidate_outcome(candidate: certificate::Candidate<'_>, first: bool, second: bool) -> bool {
    candidate.outcomes().get(first, second)
}
