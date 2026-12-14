# loopem

`#![no_std]` + `alloc` deterministic closed-loop autopilot kernel for `lupum`.

Drives `Route -> Model -> Verify -> Retry/Complete/Halt` loops under strict
safety and liveness ceilings:
- monotonic-tick lease fencing (`LeaseToken::is_valid_at`);
- bounded turn, token, micro-USD cost, and `hce::WorkBudget` ceilings;
- consecutive-failure circuit breaking;
- deterministic 64-bit FNV-1a oscillation detection halting identical failure loops.
