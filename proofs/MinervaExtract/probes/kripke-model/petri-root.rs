fn probe<I: kripke::Invariant<[u64; 3]>, F: kripke::Final<[u64; 3]>>(
    model: &PetriFixture<3>,
    invariant: &I,
    terminal: &F,
    limits: kripke::Limits,
) -> kripke::Outcome<[u64; 3], usize, I::Violation, F::Refusal, &'static str> {
    kripke::check(model, invariant, terminal, limits)
}
