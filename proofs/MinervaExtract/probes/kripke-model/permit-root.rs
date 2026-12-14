fn probe<I: kripke::Invariant<bool>, F: kripke::Final<bool>>(
    invariant: &I,
    terminal: &F,
    limits: kripke::Limits,
) -> kripke::Outcome<bool, &'static str, I::Violation, F::Refusal, Infallible> {
    kripke::check(&Permit, invariant, terminal, limits)
}
