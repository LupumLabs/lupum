import Minerva.Transition.PricedSpine

set_option autoImplicit false

/-!
# Fixed-cap observations on public spines

A residual retains the concrete histories taking the selected replies, the source
reasons already available on this spine, and whether the earlier commands fit
the cap on every alternative. Each command is tested even when it has no replies.
-/

namespace Minerva.Transition.FixedCapHistory

open TypedExitTesting PairedRowSpend PricedSpine

universe i
variable {I : Interface.{i}} {v : I.View} {d : Nat}

structure Residual (I : Interface.{i}) (v : I.View) where
  history : History I v
  seen : I.Terminal → Prop
  priorWithin : Prop

def root (H : History I v) : Residual I v := ⟨H, fun _ => False, True⟩

def Live (H : History I v) : Prop := ∃ s past, H s past

def Within (H : History I v) (b : Nat) : Prop := ∀ s past, H s past → past ≤ b

def LocalReason (H : History I v) (a : I.Command v) (z : I.Terminal) : Prop :=
  ∃ s past, H s past ∧ I.row s a (.inr z)

def ReasonAt (F : Residual I v) (a : I.Command v) (z : I.Terminal) : Prop :=
  F.seen z ∨ LocalReason F.history a z

/-- This includes terminal rows, the selected reply, and every other reply. -/
def WithinAfter (p : Pricing I) (b : Nat) (F : Residual I v) (a : I.Command v) : Prop :=
  F.priorWithin ∧ TerminalsWithin p F.history a b ∧
    ∀ r, Within (advance p F.history a r) b

/-- The residual guard is exactly a bound on each paired concrete output and
price from each reachable predecessor, including outputs with no client reply. -/
theorem withinAfter_iff_rows (p : Pricing I) (b : Nat) (F : Residual I v) (a : I.Command v) :
    WithinAfter p b F a ↔ F.priorWithin ∧ ∀ s past, F.history s past →
      ∀ o inc, p.priced s a o inc → past + inc ≤ b := by
  constructor
  · rintro ⟨prior, term, children⟩
    refine ⟨prior, fun s past h o inc row => ?_⟩
    cases o with
    | inr z => exact term s past h z inc row
    | inl out =>
      obtain ⟨r, t⟩ := out
      exact children r t (past + inc) ⟨s, past, inc, h, row, rfl⟩
  · rintro ⟨prior, rows⟩
    refine ⟨prior, fun s past h z inc row => rows s past h (.inr z) inc row, ?_⟩
    rintro r t _ ⟨s, past, inc, h, row, rfl⟩
    exact rows s past h (.inl ⟨r, t⟩) inc row

def step (p : Pricing I) (b : Nat) (F : Residual I v) (a : I.Command v) (r : I.Response a) :
    Residual I (I.next r) :=
  ⟨advance p F.history a r, ReasonAt F a, WithinAfter p b F a⟩

def Possible (H : History I v) (c : Client I d v) (e : Ending I.Terminal) : Prop :=
  ∃ s past, H s past ∧ c.Ends s e

def Source (F : Residual I v) (c : Client I d v) (z : I.Terminal) : Prop :=
  F.seen z ∨ Possible F.history c (.source z)

def Fits (p : Pricing I) (b : Nat) (F : Residual I v) (c : Client I d v) : Prop :=
  F.priorWithin ∧ Safe p c F.history b

private theorem possible_halt (H : History I v) (t : Bool) (e : Ending I.Terminal) :
    Possible H (.halt (depth := d) t) e ↔ Live H ∧ e = .verdict t := by
  constructor
  · rintro ⟨s, k, h, eq⟩
    exact ⟨⟨s, k, h⟩, eq⟩
  · rintro ⟨⟨s, k, h⟩, eq⟩
    exact ⟨s, k, h, eq⟩

private theorem source_halt (F : Residual I v) (t : Bool) (z : I.Terminal) :
    Source F (.halt (depth := d) t) z ↔ F.seen z := by
  simp only [Source, possible_halt, reduceCtorEq, and_false, or_false]

private theorem fits_halt (p : Pricing I) (b : Nat) (F : Residual I v) (t : Bool) :
    Fits p b F (.halt (depth := d) t) ↔ F.priorWithin ∧ Within F.history b := by
  apply and_congr_right
  intro _
  constructor
  · intro safe s k h
    exact reached_spend_le p _ safe h
  · rintro bound s k h e rest ⟨_, rfl⟩
    exact bound s k h

private theorem possible_act (p : Pricing I) (H : History I v) (a : I.Command v)
    (branch : (r : I.Response a) → Client I d (I.next r)) (e : Ending I.Terminal) :
    Possible H (.act a branch) e ↔
    (∃ z, LocalReason H a z ∧ e = .source z) ∨ ∃ r, Possible (advance p H a r) (branch r) e := by
  constructor
  · rintro ⟨s, k, h, (⟨z, row, eq⟩ | ⟨r, t, row, ends⟩)⟩
    · exact Or.inl ⟨z, ⟨s, k, h, row⟩, eq⟩
    · obtain ⟨inc, paid⟩ := (p.project _ _ _).1 row
      exact Or.inr ⟨r, t, k + inc, ⟨s, k, inc, h, paid, rfl⟩, ends⟩
  · rintro (⟨z, ⟨s, k, h, row⟩, eq⟩ | ⟨r, t, _, ⟨s, k, inc, h, paid, rfl⟩, ends⟩)
    · exact ⟨s, k, h, Or.inl ⟨z, row, eq⟩⟩
    · exact ⟨s, k, h, Or.inr ⟨r, t, (p.project _ _ _).2 ⟨inc, paid⟩, ends⟩⟩

private theorem verdict_act (p : Pricing I) (H : History I v) (a : I.Command v)
    (branch : (r : I.Response a) → Client I d (I.next r)) (t : Bool) :
    Possible H (.act a branch) (.verdict t) ↔
      ∃ r, Possible (advance p H a r) (branch r) (.verdict t) := by
  constructor
  · intro h
    rcases (possible_act p ..).1 h with ⟨_, _, eq⟩ | cont
    · exact nomatch eq
    · exact cont
  · exact fun h => (possible_act p ..).2 (Or.inr h)

private theorem source_act (p : Pricing I) (b : Nat) (F : Residual I v) (a : I.Command v)
    (branch : (r : I.Response a) → Client I d (I.next r)) (z : I.Terminal) :
    Source F (.act a branch) z ↔
      ReasonAt F a z ∨ ∃ r, Source (step p b F a r) (branch r) z := by
  constructor
  · rintro (prior | h)
    · exact Or.inl (Or.inl prior)
    · rcases (possible_act p ..).1 h with ⟨_, localHit, eq⟩ | ⟨r, h⟩
      · cases eq
        exact Or.inl (Or.inr localHit)
      · exact Or.inr ⟨r, Or.inr h⟩
  · rintro ((prior | localHit) | ⟨r, prior | h⟩)
    · exact Or.inl prior
    · exact Or.inr ((possible_act p ..).2 (Or.inl ⟨z, localHit, rfl⟩))
    · rcases prior with prior | localHit
      · exact Or.inl prior
      · exact Or.inr ((possible_act p ..).2 (Or.inl ⟨z, localHit, rfl⟩))
    · exact Or.inr ((possible_act p ..).2 (Or.inr ⟨r, h⟩))

private theorem fits_act (p : Pricing I) (b : Nat) (F : Residual I v) (a : I.Command v)
    (branch : (r : I.Response a) → Client I d (I.next r)) :
    Fits p b F (.act a branch) ↔
      WithinAfter p b F a ∧ ∀ r, Fits p b (step p b F a r) (branch r) := by
  simp only [Fits, safe_act_iff, step]
  constructor
  · rintro ⟨prior, term, children⟩
    have all : WithinAfter p b F a :=
      ⟨prior, term, fun r _ _ h => reached_spend_le p (branch r) (children r) h⟩
    exact ⟨all, fun r => ⟨all, children r⟩⟩
  · rintro ⟨all, children⟩
    exact ⟨all.1, all.2.1, fun r => (children r).2⟩

/-- A public interrogation with one continuing reply. The action leaves test
the command itself without requiring a designated continuation. -/
inductive Query (I : Interface.{i}) : I.View → Type i where
  | live {v : I.View} : Query I v
  | seen {v : I.View} (z : I.Terminal) : Query I v
  | within {v : I.View} : Query I v
  | sourceAt {v : I.View} (a : I.Command v) (z : I.Terminal) : Query I v
  | withinAfter {v : I.View} (a : I.Command v) : Query I v
  | follow {v : I.View} (a : I.Command v) (r : I.Response a) (tail : Query I (I.next r)) : Query I v

def Query.Holds (p : Pricing I) (b : Nat) : {v : I.View} → Query I v → Residual I v → Prop
  | _, .live, F => Live F.history
  | _, .seen z, F => F.seen z
  | _, .within, F => F.priorWithin ∧ Within F.history b
  | _, .sourceAt a z, F => ReasonAt F a z
  | _, .withinAfter a, F => WithinAfter p b F a
  | _, .follow a r q, F => q.Holds p b (step p b F a r)

def Agree (p : Pricing I) (b : Nat) (F G : Residual I v) : Prop :=
  ∀ q : Query I v, q.Holds p b F ↔ q.Holds p b G

def ClientAgree (p : Pricing I) (b : Nat) (F G : Residual I v) (c : Client I d v) : Prop :=
  (∀ t, Possible F.history c (.verdict t) ↔ Possible G.history c (.verdict t)) ∧
  (∀ z, Source F c z ↔ Source G c z) ∧ (Fits p b F c ↔ Fits p b G c)

/-- Masked observations of a partially followed spine determine every finite
client, including its two verdicts and its global all-run cap test. -/
theorem Agree.client (p : Pricing I) (b : Nat) (c : Client I d v) (F G : Residual I v)
    (agree : Agree p b F G) : ClientAgree p b F G c := by
  induction c with
  | halt t =>
    refine ⟨fun v => ?_, fun z => ?_, ?_⟩
    · rw [possible_halt, possible_halt]
      exact and_congr_left fun _ => agree .live
    · rw [source_halt, source_halt]
      exact agree (.seen z)
    · rw [fits_halt, fits_halt]
      exact agree .within
  | act a branch ih =>
    have child := fun r => ih r (step p b F a r) (step p b G a r) (fun q => agree (.follow a r q))
    refine ⟨fun t => ?_, fun z => ?_, ?_⟩
    · rw [verdict_act p, verdict_act p]
      exact exists_congr fun r => (child r).1 t
    · rw [source_act p b, source_act p b]
      exact or_congr (agree (.sourceAt a z)) (exists_congr fun r => (child r).2.1 z)
    · rw [fits_act, fits_act]
      exact and_congr (agree (.withinAfter a)) (forall_congr' fun r => (child r).2.2)

inductive Channel (Terminal : Type i) where
  | verdictTrue
  | source (reason : Terminal)
  | cap

def Observes (p : Pricing I) (b : Nat) (F : Residual I v) (c : Client I d v) :
    Channel I.Terminal → Prop
  | .verdictTrue => Possible F.history c (.verdict true)
  | .source z => Source F c z
  | .cap => Fits p b F c

def Query.channel : {v : I.View} → Query I v → Channel I.Terminal
  | _, .live => .verdictTrue
  | _, .seen z | _, .sourceAt _ z => .source z
  | _, .within | _, .withinAfter _ => .cap
  | _, .follow _ _ tail => tail.channel

def Query.depth : {v : I.View} → Query I v → Nat
  | _, .live | _, .seen _ | _, .within => 0
  | _, .sourceAt _ _ | _, .withinAfter _ => 1
  | _, .follow _ _ tail => tail.depth + 1

def Query.spine : {v : I.View} → (q : Query I v) → Spine I q.depth v
  | _, .live => .halt true
  | _, .seen _ | _, .within => .halt false
  | _, .sourceAt a _ | _, .withinAfter a => .last a
  | _, .follow a r q => .follow a r q.spine

/-- A missing verdict in any finite client produces a liveness query of at most
that depth. The selected leaf of its compiled spine returns true for either
target verdict. All alternative replies return false. -/
theorem verdict_query (p : Pricing I) (b : Nat) (c : Client I d v) (F G : Residual I v)
    (t : Bool) (hit : Possible F.history c (.verdict t))
    (miss : ¬ Possible G.history c (.verdict t)) :
    ∃ q : Query I v, q.channel = .verdictTrue ∧ q.depth ≤ d ∧
      q.Holds p b F ∧ ¬ q.Holds p b G := by
  induction c with
  | halt verdict =>
    obtain ⟨live, eq⟩ := (possible_halt ..).1 hit
    exact ⟨.live, rfl, Nat.zero_le _, live, fun h => miss ((possible_halt ..).2 ⟨h, eq⟩)⟩
  | act a branch ih =>
    obtain ⟨r, child⟩ := (verdict_act p ..).1 hit
    obtain ⟨q, channel, depth, hit', miss'⟩ := ih r (step p b F a r) (step p b G a r) child
      (fun h => miss ((verdict_act p ..).2 ⟨r, h⟩))
    exact ⟨.follow a r q, channel, Nat.succ_le_succ depth, hit', miss'⟩

/-- A missing source ending gives a query for the same reason. A terminal-only
last action needs no publicly inhabitable reply. -/
theorem source_query (p : Pricing I) (b : Nat) (c : Client I d v) (F G : Residual I v)
    (z : I.Terminal) (hit : Source F c z) (miss : ¬ Source G c z) :
    ∃ q : Query I v, q.channel = .source z ∧ q.depth ≤ d ∧
      q.Holds p b F ∧ ¬ q.Holds p b G := by
  induction c with
  | halt verdict =>
    exact ⟨.seen z, rfl, Nat.zero_le _, (source_halt ..).1 hit, fun h => miss ((source_halt ..).2 h)⟩
  | act a branch ih =>
    rcases (source_act p b ..).1 hit with here | ⟨r, child⟩
    · exact ⟨.sourceAt a z, rfl, Nat.succ_le_succ (Nat.zero_le _), here,
        fun h => miss ((source_act p b ..).2 (Or.inl h))⟩
    · obtain ⟨q, channel, depth, hit', miss'⟩ := ih r (step p b F a r) (step p b G a r) child
        (fun h => miss ((source_act p b ..).2 (Or.inr ⟨r, h⟩)))
      exact ⟨.follow a r q, channel, Nat.succ_le_succ depth, hit', miss'⟩

/-- A concrete overspending run and a universal bound on the other history
produce a query whose compiled spine still separates those same histories.
A threshold never needs a maximum witness. -/
theorem cap_query_of_run (p : Pricing I) (b : Nat) (c : Client I d v) (F G : Residual I v)
    {s : I.State v} {past : Nat} (hs : F.history s past) {e : Ending I.Terminal} {rest : Nat}
    (run : Runs p c s e rest) (over : b < past + rest) (safe : Fits p b G c) :
    ∃ q : Query I v, q.channel = .cap ∧ q.depth ≤ d ∧
      q.Holds p b G ∧ ¬ q.Holds p b F := by
  induction c generalizing e past rest with
  | halt verdict =>
    obtain ⟨_, rfl⟩ := run
    exact ⟨.within, rfl, Nat.zero_le _, (fits_halt ..).1 safe,
      fun h => Nat.not_lt_of_ge (h.2 s past hs) over⟩
  | act a branch ih =>
    obtain ⟨all, children⟩ := (fits_act ..).1 safe
    rcases run with ⟨z, row, _⟩ | ⟨r, t, inc, k, row, tail, rfl⟩
    · exact ⟨.withinAfter a, rfl, Nat.succ_le_succ (Nat.zero_le _), all,
        fun h => Nat.not_lt_of_ge (h.2.1 s past hs z rest row) over⟩
    · have reached : (step p b F a r).history t (past + inc) :=
        ⟨s, past, inc, hs, row, rfl⟩
      obtain ⟨q, channel, depth, hit', miss'⟩ := ih r (step p b F a r) (step p b G a r)
        reached tail (Nat.add_assoc past inc k ▸ over) (children r)
      exact ⟨.follow a r q, channel, Nat.succ_le_succ depth, hit', miss'⟩

variable [responseEq : ∀ {v} (a : I.Command v), DecidableEq (I.Response a)]

private def keep (a : I.Command v) (r : I.Response a) (c : Client I d (I.next r))
    (reply : I.Response a) : Client I d (I.next reply) :=
  if h : r = reply then h ▸ c else .halt false

private theorem keep_same (a : I.Command v) (r : I.Response a) (c : Client I d (I.next r)) :
    keep a r c r = c := by
  unfold keep
  rw [dif_pos rfl]

private theorem observes_follow (p : Pricing I) (b : Nat) (F : Residual I v)
    (a : I.Command v) (r : I.Response a) (c : Client I d (I.next r)) (o : Channel I.Terminal) :
    Observes p b F (.act a (keep a r c)) o ↔ Observes p b (step p b F a r) c o := by
  cases o with
  | verdictTrue =>
    rw [Observes, verdict_act p, Observes]
    constructor
    · rintro ⟨reply, h⟩
      by_cases eq : r = reply
      · subst reply
        simpa only [step, keep_same] using h
      · rw [keep, dif_neg eq, possible_halt] at h
        exact nomatch h.2
    · intro h
      exact ⟨r, by simpa only [step, keep_same] using h⟩
  | source z =>
    rw [Observes, source_act p b, Observes]
    constructor
    · rintro (prior | ⟨reply, h⟩)
      · exact Or.inl prior
      · by_cases eq : r = reply
        · subst reply
          simpa only [keep_same] using h
        · rw [keep, dif_neg eq, source_halt] at h
          exact Or.inl h
    · exact fun h => Or.inr ⟨r, by simpa only [keep_same] using h⟩
  | cap =>
    rw [Observes, fits_act, Observes]
    constructor
    · intro h
      simpa only [keep_same] using h.2 r
    · intro h
      refine ⟨h.1, fun reply => ?_⟩
      by_cases eq : r = reply
      · subst reply
        simpa only [keep_same] using h
      · rw [keep, dif_neg eq, fits_halt]
        exact ⟨h.1, h.1.2.2 reply⟩

/-- Compilation realizes each residual query with the same Boolean fallback.
The liveness query returns true only at the selected leaf. -/
theorem Query.observes_spine (p : Pricing I) (b : Nat) (q : Query I v) (F : Residual I v) :
    Observes p b F (q.spine.toClient false) q.channel ↔ q.Holds p b F := by
  induction q with
  | live =>
    change Possible F.history (.halt true) (.verdict true) ↔ Live F.history
    simp only [possible_halt, and_true]
  | seen z => exact source_halt F false z
  | within => exact fits_halt p b F false
  | sourceAt a z =>
    change Source F (.act a fun _ => .halt false) z ↔ ReasonAt F a z
    rw [source_act p b]
    exact ⟨fun h => h.elim id (fun ⟨r, h⟩ => (source_halt _ _ _).1 h), Or.inl⟩
  | withinAfter a =>
    change Fits p b F (.act a fun _ => .halt false) ↔ WithinAfter p b F a
    rw [fits_act]
    exact ⟨And.left, fun h => ⟨h, fun r => (fits_halt ..).2 ⟨h, h.2.2 r⟩⟩⟩
  | follow a r tail ih =>
    exact (observes_follow p b F a r (tail.spine.toClient false) tail.channel).trans (ih _)

omit responseEq in
theorem ClientAgree.observes (p : Pricing I) (b : Nat) {F G : Residual I v} {c : Client I d v}
    (h : ClientAgree p b F G c) (o : Channel I.Terminal) :
    Observes p b F c o ↔ Observes p b G c o := by
  cases o with
  | verdictTrue => exact h.1 true
  | source z => exact h.2.1 z
  | cap => exact h.2.2

theorem agree_iff_clients (p : Pricing I) (b : Nat) (F G : Residual I v) :
    Agree p b F G ↔ ∀ (d : Nat) (c : Client I d v), ClientAgree p b F G c := by
  constructor
  · exact fun h _ c => h.client p b c F G
  · intro h q
    rw [← q.observes_spine p b F, ← q.observes_spine p b G]
    exact (h q.depth _).observes p b _

/-- Contextual equivalence at one fixed threshold, directly on the complete
histories. Neither maxima nor a finiteness hypothesis on the priced rows is used. -/
def Contextual (p : Pricing I) (b : Nat) (H G : History I v) : Prop :=
  ∀ (d : Nat) (c : Client I d v),
    (∀ e, Possible H c e ↔ Possible G c e) ∧ (Safe p c H b ↔ Safe p c G b)

theorem contextual_iff_queries (p : Pricing I) (b : Nat) (H G : History I v) :
    Contextual p b H G ↔ Agree p b (root H) (root G) := by
  rw [agree_iff_clients]
  constructor
  · intro h d c
    obtain ⟨ends, safe⟩ := h d c
    refine ⟨fun t => ends (.verdict t), fun z => ?_, ?_⟩
    · simpa only [Source, root, false_or] using ends (.source z)
    · simpa only [Fits, root, true_and] using safe
  · intro h d c
    obtain ⟨verdict, source, safe⟩ := h d c
    refine ⟨fun e => ?_, ?_⟩
    · cases e with
      | verdict t => exact verdict t
      | source z => simpa only [Source, root, false_or] using source z
    · simpa only [Fits, root, true_and] using safe

/-- A concrete failed query gives the actual same-view separating client. -/
theorem Query.separates (p : Pricing I) (b : Nat) (q : Query I v) (F G : Residual I v)
    (hit : q.Holds p b F) (miss : ¬ q.Holds p b G) :
    Observes p b F (q.spine.toClient false) q.channel ∧
    ¬ Observes p b G (q.spine.toClient false) q.channel :=
  ⟨(q.observes_spine p b F).2 hit, fun h => miss ((q.observes_spine p b G).1 h)⟩

end Minerva.Transition.FixedCapHistory
/-- info: 'Minerva.Transition.FixedCapHistory.Agree.client' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistory.Agree.client

/-- info: 'Minerva.Transition.FixedCapHistory.Query.observes_spine' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistory.Query.observes_spine

/-- info: 'Minerva.Transition.FixedCapHistory.agree_iff_clients' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistory.agree_iff_clients

/-- info: 'Minerva.Transition.FixedCapHistory.contextual_iff_queries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistory.contextual_iff_queries

/-- info: 'Minerva.Transition.FixedCapHistory.Query.separates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistory.Query.separates
/-- info: 'Minerva.Transition.FixedCapHistory.withinAfter_iff_rows' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistory.withinAfter_iff_rows
/-- info: 'Minerva.Transition.FixedCapHistory.verdict_query' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistory.verdict_query

/-- info: 'Minerva.Transition.FixedCapHistory.source_query' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistory.source_query

/-- info: 'Minerva.Transition.FixedCapHistory.cap_query_of_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistory.cap_query_of_run

/-- info: 'Minerva.Transition.FixedCapHistory.ClientAgree.observes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistory.ClientAgree.observes
