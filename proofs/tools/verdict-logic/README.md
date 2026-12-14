# Verdict logic lab (placeholder name; the owner may rename it)

Competing hypotheses about how a store of checker verdicts publishes, shows and combines verdicts, tested by counterexamples on a model.
The model is abstract and nothing here is a statement about merci's code; how it bears on merci-trace is discussed intake, which is outside this tree.

Definitions: `VerdictLogic.lean` (core Lean 4.31.0, no imports, an isolated Lake package); each definition's docstring states its meaning.

## Hypotheses

Each is a `Prop` over `o : Observe K`, `r : Rule K`, for `K` with decidable equality; the statement is the Lean body.

| Name | Statement |
| --- | --- |
| `V0` | `∀ h a, a.truth = .pass → a.post = some a.pre → a.writes = true → status (step r o (replay r o h) a) a.pre = .current .pass` |
| `V1t` | `∀ h k t, AllSteady h → AllWritten h → lastTruth k h = some t → t.negative = true → status (replay r o h) k ≠ .current .pass` |
| `V1o` | `∀ h k res, AllWritten h → lastSeen o k h = some res → res.negative = true → status (replay r o h) k ≠ .current .pass` |
| `V2` | `∀ h a, a.truth = .silent → core (step r o (replay r o h) a) = core (replay r o h)` |
| `V3` | `∀ h a rec, a.truth = .silent → a.writes = true → replay r o h = some rec → rec.key = a.pre → status (step r o (replay r o h) a) a.pre = .held` |
| `V4` | `∀ h a, a.truth = .silent → step r o (replay r o h) a = replay r o h` |
| `V5` | `∀ h k, AllSteady h → status (replay r o h) k = .current .pass → ∃ a ∈ h, a.read = k ∧ a.truth = .pass` |
| `V9` | `∀ h a rec, a.Steady → step r o (replay r o h) a = some rec → core (replay r o h) = some (rec.key, rec.verdict) ∨ rec.key = a.read` |
| `Memo` | `∀ h a rec, replay r o h = some rec → rec.key = a.pre → step r o (replay r o h) a = replay r o h` |

## Proved facts and impossibilities

All for every `K` with decidable equality; `p` ranges over policies, `r` over arbitrary rules `Store K → Seen K → Store K`.

| Theorem | Statement |
| --- | --- |
| `v0_of` | `∀ o, o.Std → ∀ p, p.PublishesBoundPass → V0 o (rule p)` |
| `v1t_of` | `∀ o, o.Std → ∀ p, p.KeepsNegatives → Covers o p → V1t o (rule p)` |
| `v1o_of` | `∀ o p, p.KeepsNegatives → V1o o (rule p)` |
| `v2_of`, `v3_of`, `v4_of` | `∀ o, o.Std → ∀ p,` `p.ErrorsNoVerdict → V2 o (rule p)`; `p.HoldsOnError → V3 o (rule p)`; `p.KeepsOnError → V4 o (rule p)` |
| `v5_of`, `v9_of`, `memo_of` | `∀ o, o.Std → ∀ p,` `p.PassOnlyBound → V5 o (rule p)`; `p.PutsOnlyBound → V9 o (rule p)`; `p.KeepsSameKey → Memo o (rule p)` |
| `draftSeen_std`, `captureSeen_std` | `draftSeen.Std`, `captureSeen.Std` |
| `covers_captureSeen`, `covers_draftSeen` | `∀ p, p.KeepsNegatives → Covers captureSeen p`; `∀ p, p.KeepsNegatives → p.GuardsStopped → Covers draftSeen p` |
| `no_rule_meets_v0_v3_v4` (I1) | `∀ o r (k : K), ¬ (V0 o r ∧ V3 o r ∧ V4 o r)` |
| `no_rule_meets_v0_v1t_memo` (I2) | `∀ o r (k : K), ¬ (V0 o r ∧ V1t o r ∧ Memo o r)`; `Memo` is a rule ignoring a rerun's result, not a cache that skips the checker |
| `no_holdless_policy_meets_v0_v1t_v9` (I3) | `∀ o, o.Std → (∀ a k', o {a with read := k'} = o a) → ∀ p, (∀ same res b, p same res b ≠ .hold) → ∀ k k' : K, k ≠ k' → ¬ (V0 o (rule p) ∧ V1t o (rule p) ∧ V9 o (rule p))` |
| `no_rule_meets_v0_v1t_v4_when_a_failure_looks_silent` (I4) | `∀ o r a b, a.truth.negative = true → b.truth = .silent → a.Steady → a.writes = true → b.writes = true → o a = o b → ¬ (V0 o r ∧ V1t o r ∧ V4 o r)` |
| `no_rule_meets_v0_v1t_v4_when_lost_looks_silent` (I4a) | `∀ o, (∀ a, o {a with truth := .lost} = o {a with truth := .silent}) → ∀ r (k : K), ¬ (V0 o r ∧ V1t o r ∧ V4 o r)` |
| `draftSeen_identifies_lost_with_silent` | `∀ a, draftSeen {a with truth := .lost} = draftSeen {a with truth := .silent}` |
| `no_rule_meets_v0_v1t_v4_when_the_runner_misses_a_failure` (I4b) | `∀ recovers r a, a.truth = .lost → recovers a = false → a.Steady → a.writes = true → ¬ (V0 (boundedSeen recovers) r ∧ V1t (boundedSeen recovers) r ∧ V4 (boundedSeen recovers) r)` |
| `holdKeepBound_meets_v0_v1t_v4_when_no_failure_looks_silent` (I4c) | `∀ o, o.Std → (∀ a b, a.truth.negative = true → b.truth = .silent → a.Steady → a.writes = true → b.writes = true → o a ≠ o b) → V0 o (rule holdKeepBound) ∧ V1t o (rule holdKeepBound) ∧ V4 o (rule holdKeepBound)` |
| `v0_v1t_v4_attainable_iff_no_failure_looks_silent` | `∀ o, o.Std → ((∃ r, V0 o r ∧ V1t o r ∧ V4 o r) ↔ ∀ a b, a.truth.negative = true → b.truth = .silent → a.Steady → a.writes = true → b.writes = true → o a ≠ o b)` |
| `draftSeen_v1t_takes_every_stopped_run_off_a_pass` (I5) | `∀ r, V0 draftSeen r → V1t draftSeen r → ∀ k k', status (r (some ⟨k, .pass, false⟩) ⟨k', .stopped, false⟩) k ≠ .current .pass` |
| `draftSeen_v0_v1t_v2_hold_a_pass_on_every_stopped_run` (I5a) | `∀ r, V0 draftSeen r → V1t draftSeen r → V2 draftSeen r → ∀ k k', r (some ⟨k, .pass, false⟩) ⟨k', .stopped, false⟩ = some ⟨k, .pass, true⟩` |
| `an_unwritten_failure_survives_every_rule` (I6) | `∀ o r (k : K), V0 o r → AllSteady [ap, af] ∧ lastTruth k [ap, af] = some .fail ∧ status (replay r o [ap, af]) k = .current .pass`, where `ap = ⟨k, k, .pass, some k, true⟩` and `af = ⟨k, k, .fail, some k, false⟩`: a failure whose key would read back unchanged and whose store update would not take effect |
| `<rule>_under_<o>_profile` | for each of the eight policies `merciAsRead`, `memo`, `failClosed`, `bindNegatives`, `contest`, `holdKeep`, `holdHold`, `holdStopped` and `o` in `draftSeen`, `captureSeen`, at `K = Nat`, which of V0, V1t, V1o, V2, V3, V4, V5, V9 hold (`Memo` too for `memo`); each negation by a witness history in the Lean file |
| `noReread_fails_v5`, `keepAll_fails_v0` | the policies `noReread` and `keepAll` have no profile, only these refutations, `¬ V5` and `¬ V0` respectively, each under `draftSeen` and under `captureSeen`, at `K = Nat` |
| `holdKeepBound_differs_from_holdKeep_only_on_bound_stopped` | the policy `holdKeepBound` has no profile; besides I4c it has this theorem and the three local conditions `holdKeepBound_publishes_bound_pass`, `holdKeepBound_keeps_negatives`, `holdKeepBound_keeps_on_error` |

## Maximal sets per observation function

Rules meeting V0, any nonempty `K`; sets are subsets of {V1t, V1o, V2, V3, V4, V5, V9}.

| Observation | Maximal sets, with a rule meeting each | Excluded pairs | Theorem |
| --- | --- | --- | --- |
| `draftSeen` | {V1t, V1o, V2, V3, V5, V9}: `holdStopped`; {V1o, V2, V4, V5, V9}: `holdKeep` | {V3, V4} (I1), {V1t, V4} (I4a) | `under_draftSeen_two_maximal_sets_split_on_v4` |
| `captureSeen` | {V1t, V1o, V2, V3, V5, V9}: `holdHold`; {V1t, V1o, V2, V4, V5, V9}: `holdKeep` | {V3, V4} (I1) | `under_captureSeen_two_maximal_sets_split_on_v3_v4` |

## Aggregation, V8 and agreement

| Theorem | Statement |
| --- | --- |
| `best_fails_v6`, `ledger_fails_v7`, `guarded_meets_v6`, `guarded_meets_v7`, `ledger_meets_v6`, `best_meets_v7` | `¬ V6 best` (witness `[.refuted, .holds]`), `¬ V7 ledger` (witness `[.pending, .holds]`), `V6 guarded`, `V7 guarded`, `V6 ledger`, `V7 best` |
| `guarded_of_same_members` | `∀ l l', (∀ x, l.contains x = l'.contains x) → guarded l = guarded l'` |
| `guarded_append_comm`, `guarded_append_self` | `guarded (l₁ ++ l₂) = guarded (l₂ ++ l₁)`; `guarded (l ++ l) = guarded l` |
| `guarded_mono_of_not_refuted` | `∀ l s, s ≠ .refuted → (guarded l).rank ≤ (guarded (s :: l)).rank` |
| `guarded_is_lowered_by_a_refutation_and_ignores_a_plain_failure` | `guarded [.holds] = .supported ∧ guarded [.refuted, .holds] = .refuted ∧ guarded [.failed, .holds] = .supported` |
| `strict_meets_v6_v7`, `strict_differs_from_guarded_on_pending` | `V6 strict ∧ V7 strict`; `strict [.pending] ≠ guarded [.pending]` |
| `guarded_is_the_only_extension_of_best_where_a_refutation_decides` | `∀ f, (∀ l, l.contains .refuted = true → f l = .refuted) → (∀ l, l.contains .refuted = false → f l = best l) → ∀ l, f l = guarded l` |
| `empty_support_list_is_supported_only_by_ledger` | `ledger [] = .supported ∧ best [] = .unsupported ∧ guarded [] = .unsupported` |
| `merciKani_fails_v8`, `classify_meets_v8` | `¬ V8 merciKani`; `V8 classifyVerdict` (a reported positive count, not that a check was reached) |
| `agreement_sound_iff_front_sound` | `∀ truthS truthT f b₁ b₂, (∀ t, b₁ t = true ↔ truthT t) → (∀ t, b₂ t = true ↔ truthT t) → ((∀ s, Agree f b₁ b₂ s → truthS s) ↔ FrontSound truthS truthT f)` |
| `shared_faulty_front_passes_a_false_statement` | `Agree (fun _ : Bool => true) id id false ∧ ¬ (false = true) ∧ ∀ t : Bool, id t = true ↔ t = true` |

## Hypotheses V10 to V16

Definitions, as in the Lean file.

| Name | Definition |
| --- | --- |
| `PrefixMonotone neg` | `∀ p q : List L, neg p = true → neg (p ++ q) = true` |
| `oneSummaryNeg isSummary failed l` | `failed x` when `l.filter isSummary = [x]`, otherwise `false` |
| `stepReg r o s a` | `if a.writes then r (act .hold s a.pre) (o a) else act .hold s a.pre` |
| `replayReg r o h` | `h.foldl (stepReg r o) none` |
| `V0reg` | `∀ h a, a.truth = .pass → a.post = some a.pre → a.writes = true → status (stepReg r o (replayReg r o h) a) a.pre = .current .pass` |
| `V1tReg` | `∀ h k t, AllSteady h → lastTruth k h = some t → t.negative = true → status (replayReg r o h) k ≠ .current .pass` |
| `V4reg` | `∀ h a, a.truth = .silent → stepReg r o (replayReg r o h) a = replayReg r o h` |
| `V1tAll` | `∀ h k t, AllSteady h → lastTruth k h = some t → t.negative = true → status (replay r o h) k ≠ .current .pass` |
| `V9r` | `∀ h a rec₀ rec, a.Steady → replay r o h = some rec₀ → rec₀.held = true → step r o (replay r o h) a = some rec → rec.held = false → rec.key = a.read` |
| `releaseOnPass` | on `some r` and `x` with `x.result = .pass ∧ r.key = x.pre`: `some { r with held := false }`; otherwise `rule holdStopped s x` |
| `Clauses` | seven `Bool` fields `v1t`, `v1o`, `v2`, `v3`, `v4`, `v5`, `v9` |
| `Meets o r c` | `(c.v1t = true → V1t o r) ∧ (c.v1o = true → V1o o r) ∧ (c.v2 = true → V2 o r) ∧ (c.v3 = true → V3 o r) ∧ (c.v4 = true → V4 o r) ∧ (c.v5 = true → V5 o r) ∧ (c.v9 = true → V9 o r)` |
| `Collision o` | `∃ a b, a.truth.negative = true ∧ b.truth = .silent ∧ a.Steady ∧ a.writes = true ∧ b.writes = true ∧ o a = o b` |
| `holdAll` | a bound `pass` gives `.put .pass`; every other cell gives `.hold` |
| `RefFree l` | `l.contains .refuted = false` |
| `Calibration f` | `f [] = .unsupported ∧ ∀ x, x ≠ .refuted → f [x] = x.merci` |
| `Veto f` | `∀ l, l.contains .refuted = true → f l = .refuted` |
| `NoDilution f` | `∀ l₁ l₂ x, x ≠ .refuted → RefFree (l₁ ++ l₂) → (f (l₁ ++ l₂)).rank ≤ (f (l₁ ++ x :: l₂)).rank` |
| `NoInvented f` | `∀ l, RefFree l → f l = .unsupported ∨ ∃ x ∈ l, f l = x.merci` |
| `promote l` | `if l.contains .refuted then .refuted else if l.contains .opened && l.contains .pending then .supported else best l` |
| `weakest l` | `.refuted` if `l.contains .refuted`; otherwise `.unsupported` on `[]` and `worstFrom s.merci t` on `s :: t`, where `worstFrom a [] = a` and `worstFrom a (s :: t) = worstFrom (a.lo s.merci) t` |
| `Standing.lo a b` | `if a.rank ≤ b.rank then a else b` |
| `Standing.merge a b` | `if a = .refuted ∨ b = .refuted then .refuted else a.max b` |
| `Poly2`, `Poly2.eval` | terms `x`, `y`, `const c`, `lo p q`, `hi p q`, evaluated with `Standing.lo` and `Standing.max` |
| `ReachLine` | fields `checks`, `unreachable`, `failed : Nat` and `successful`, `exitZero : Bool`; `ReachLine.line` drops `unreachable` |
| `V16 read` | `∀ l, read l = .pass → l.unreachable < l.checks` |
| `countRead l`, `reachRead l` | `classifyVerdict l.line`; `if l.unreachable < l.checks then classifyVerdict l.line else .fail` |

| Theorem | Statement |
| --- | --- |
| `lineLocal_prefixMonotone` (V10) | `∀ isNeg : L → Bool, PrefixMonotone (fun l : List L => l.any isNeg)` |
| `noNegative_not_prefixMonotone` (V10) | `∀ isNeg x, isNeg x = true → ¬ PrefixMonotone (fun l : List L => !(l.any isNeg))` |
| `oneSummary_not_prefixMonotone` (V10) | `∀ isSummary failed x y, isSummary x = true → isSummary y = true → failed x = true → ¬ PrefixMonotone (oneSummaryNeg isSummary failed)` |
| `boundedSeen_std` | `∀ recovers, Observe.Std (boundedSeen recovers)` |
| `boundedSeen_v0_v1t_v4_iff_every_lost_recovered` (V11) | `∀ recovers, (∃ r, V0 (boundedSeen recovers) r ∧ V1t (boundedSeen recovers) r ∧ V4 (boundedSeen recovers) r) ↔ ∀ a, a.truth = .lost → a.Steady → a.writes = true → recovers a = true` |
| `v0reg_of` (V12) | `∀ o, o.Std → ∀ p, p.PublishesBoundPass → V0reg o (rule p)` |
| `v1treg_of` (V12) | `∀ o, o.Std → ∀ p, p.PassOnlyBound → V1tReg o (rule p)` |
| `registered_merciAsRead_meets_v0reg_v1treg` (V12) | `∀ o, o.Std → V0reg o (rule merciAsRead) ∧ V1tReg o (rule merciAsRead)` |
| `no_unregistered_rule_meets_v0_v1tAll` (V12) | `∀ o r (k : K), V0 o r → ¬ V1tAll o r` |
| `no_registered_rule_meets_v0reg_v4reg` (V12) | `∀ o r (k : K), ¬ (V0reg o r ∧ V4reg o r)` |
| `guarded_iff_four_axioms` (V13) | `∀ f, (Calibration f ∧ Veto f ∧ NoDilution f ∧ NoInvented f) ↔ ∀ l, f l = guarded l` |
| `best_fails_only_veto` (V13) | `Calibration best ∧ NoDilution best ∧ NoInvented best ∧ best [.refuted, .holds] = .supported ∧ ¬ Veto best` |
| `promote_fails_only_noInvented` (V13) | `Calibration promote ∧ Veto promote ∧ NoDilution promote ∧ promote [.opened, .pending] = .supported ∧ ¬ NoInvented promote` |
| `weakest_fails_only_noDilution` (V13) | `Calibration weakest ∧ Veto weakest ∧ NoInvented weakest ∧ weakest [.holds] = .supported ∧ weakest [.holds, .failed] = .unsupported ∧ ¬ NoDilution weakest` |
| `guarded_append_merge` (V13) | `∀ l₁ l₂, guarded (l₁ ++ l₂) = (guarded l₁).merge (guarded l₂)` |
| `Poly2.evalN_normal` (V13) | `∀ p b, (∀ x, x ≤ 4 → p.evalN x b = max (p.evalN 0 b) (min x (p.evalN 4 b))) ∧ p.evalN 0 b ≤ p.evalN 4 b`, where `Poly2.evalN` evaluates on ranks with `min` and `max` |
| `merge_not_lattice_polynomial` (V13) | `¬ ∃ p : Poly2, ∀ a b, p.eval a b = a.merge b` |
| `v9r_of` (V14) | `∀ o, o.Std → ∀ p, p.PutsOnlyBound → V9r o (rule p)` |
| `releaseOnPass_fails_v9r` (V14) | at `K = Nat`: `replay releaseOnPass draftSeen [passAt0, silentAt0] = some ⟨0, .pass, true⟩ ∧ step releaseOnPass draftSeen (some ⟨0, .pass, true⟩) ⟨0, 1, .pass, none, true⟩ = some ⟨0, .pass, false⟩ ∧ core (some ⟨0, .pass, true⟩) = core (some ⟨0, .pass, false⟩) ∧ ¬ V9r draftSeen releaseOnPass` |
| `holdAll_meets_v0_v1t_v1o_v2_v3_v5_v9` (V15) | `∀ o, o.Std → V0 o (rule holdAll) ∧ V1t o (rule holdAll) ∧ V1o o (rule holdAll) ∧ V2 o (rule holdAll) ∧ V3 o (rule holdAll) ∧ V5 o (rule holdAll) ∧ V9 o (rule holdAll)` |
| `attainable_iff` (V15) | `∀ o, o.Std → ∀ (k : K) c, (∃ r, V0 o r ∧ Meets o r c) ↔ ¬ (c.v3 = true ∧ c.v4 = true) ∧ ¬ (c.v1t = true ∧ c.v4 = true ∧ Collision o)` |
| `draftSeen_collides`, `captureSeen_never_collides` (V15) | `∀ k : K, Collision draftSeen`; `¬ Collision captureSeen` |
| `countRead_fails_v16` (V16) | `countRead ⟨1, 1, 0, true, true⟩ = .pass ∧ ¬ V16 countRead` |
| `reachRead_meets_v16`, `positive_count_of_v16` (V16) | `V16 reachRead`; `∀ read, V16 read → ∀ l, read l = .pass → 0 < l.checks` |

## Observed

Kani 0.62.0 (macOS arm64, 7 December 2026), `--output-format terse`; harness files are in session scratch, not in this tree.

* Harness `kani::assume(x && !x)` and no assertion (`empty.rs`, SHA-256 `31fa8492...`): exit 0, `** 0 of 0 failed`, `VERIFICATION:- SUCCESSFUL`. Recorded as `observedAssumeFalse`.
* The same assume, then an assertion (`vacuous.rs`, `b0e642ac...`): exit 0, `** 0 of 1 failed (1 unreachable)`, `VERIFICATION:- SUCCESSFUL`.

## Not modelled

* Any implementation; what a key digests; any property of a hash; outputs of a check.
* A runner whose recovery of a negative is not a function of the attempt's fields.
* Substitution of one record for another on publication; premises of a claim; per-target applicability; concurrency.
* Deletion is not excluded: the named policies have no delete action, but an arbitrary `Rule` may clear the store by returning `none`, and V9 constrains only a step that leaves a record.

## How to check

From this directory, with the Lean 4.31.0 toolchain binary (no Lake): `~/.elan/toolchains/leanprover--lean4---v4.31.0/bin/lean VerdictLogic.lean`.
Expected: exit 0, no warnings, a few seconds. The `#print axioms` lines cover all 202 theorems: 44 depend on no axiom, 130 on `propext` only, 25 on `propext` and `Quot.sound`, 3 on `Quot.sound` only; none on `Classical.choice`, `sorryAx` or a `native_decide` axiom.
