import Anna.Positions
import Anna.Search

/-! A reader stops at the first complete record or overlength witness.
    Input held across calls is the exact unconsumed prefix. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.position

namespace Anna.Chunks

abbrev Bytes := List Std.U8
abbrev Event := Position × Bytes
abbrev Verify := Position → Bytes → Bool

inductive Mark (E : Type) where
  | record
  | limit (error : E)

/-- A step ends on a nonempty, representable, uniquely delimited word. -/
structure Code (E : Type) where
  word : Bytes → Mark E → Prop
  progress : ∀ {xs tag}, word xs tag → 0 < xs.length
  bounded : ∀ {xs tag}, word xs tag → ∃ n : Std.Usize, n.val = xs.length
  unique : ∀ {x y a b}, word x a → word y b → x <+: y → x = y ∧ a = b

variable {E : Type}

inductive Tail (E : Type) where
  | pending (held : Bytes)
  | over (error : E) (unread : Bytes)
  | corrupt (interior : Bool)

/-- Overlength leaves the suffix unread. Failed verification consumes it. -/
inductive First (c : Code E) (xs : Bytes) : Option (Bytes × Mark E × Bytes) → Prop where
  | need (more : ∀ w tag, c.word w tag → ¬ w <+: xs) : First c xs none
  | found {w rest tag} (valid : c.word w tag) (split : w ++ rest = xs) :
      First c xs (some (w, tag, rest))

theorem first_unique {c : Code E} {xs : Bytes} {a b : Option (Bytes × Mark E × Bytes)}
    (ha : First c xs a) (hb : First c xs b) : a = b := by
  cases ha with
  | need h =>
    cases hb with
    | need => rfl
    | found v eq => exact (h _ _ v ⟨_, eq⟩).elim
  | @found w rest tag v eq =>
    cases hb with
    | need h => exact (h _ _ v ⟨_, eq⟩).elim
    | @found y suffix other u same =>
      have pair : w = y ∧ tag = other := by
        rcases Search.comparable (show w <+: xs from ⟨_, eq⟩) (show y <+: xs from ⟨_, same⟩) with p | p
        · exact c.unique v u p
        · have both := c.unique u v p
          exact ⟨both.1.symm, both.2.symm⟩
      obtain ⟨rfl, rfl⟩ := pair
      rw [List.append_cancel_left (eq.trans same.symm)]

/-- info: 'Anna.Chunks.first_unique' does not depend on any axioms -/
#guard_msgs in
#print axioms first_unique

/-- A complete word advances the extracted counters exactly once. -/
def Advances (p : Position) (w : Bytes) (q : Position) : Prop :=
  ∃ n : Std.Usize, n.val = w.length ∧ p.after n = ok q

private theorem advance_unique {p q r : Position} {w : Bytes}
    (a : Advances p w q) (b : Advances p w r) : q = r := by
  obtain ⟨i, hi, first⟩ := a
  obtain ⟨j, hj, second⟩ := b
  rw [(UScalar.eq_equiv _ _).mpr (hi.trans hj.symm)] at first
  exact Result.ok.inj (first.symm.trans second)

inductive Run (c : Code E) (check : Verify) :
    Position → Bytes → List Event → Position → Tail E → Prop where
  | pending {p xs} (h : First c xs none) : Run c check p xs [] p (.pending xs)
  | over {p xs w e rest} (h : First c xs (some (w, .limit e, rest))) :
      Run c check p xs [] p (.over e rest)
  | rejected {p xs w rest} (h : First c xs (some (w, .record, rest))) (bad : check p w = false) :
      Run c check p xs [] p (.corrupt (decide (0 < rest.length)))
  | emit {p xs w rest q events last tail} (h : First c xs (some (w, .record, rest)))
      (good : check p w = true) (next : Advances p w q) (later : Run c check q rest events last tail) :
      Run c check p xs ((p, w) :: events) last tail

theorem run_exists (c : Code E) (check : Verify) (p : Position) (xs : Bytes) :
    ∃ events last tail, Run c check p xs events last tail := by
  by_cases closed : ∃ w tag, c.word w tag ∧ w <+: xs
  · obtain ⟨w, tag, valid, rest, eq⟩ := closed
    have first : First c xs (some (w, tag, rest)) := .found valid eq
    cases tag with
    | limit e => exact ⟨_, _, _, .over first⟩
    | record =>
      cases verdict : check p w with
      | false => exact ⟨_, _, _, .rejected first verdict⟩
      | true =>
        obtain ⟨n, nv⟩ := c.bounded valid
        obtain ⟨q, step⟩ : ∃ q, p.after n = ok q := ⟨_, rfl⟩
        obtain ⟨_, _, _, run⟩ := run_exists c check q rest
        exact ⟨_, _, _, .emit first verdict ⟨n, nv, step⟩ run⟩
  · exact ⟨_, _, _, .pending (.need fun w k h p => closed ⟨w, k, h, p⟩)⟩
termination_by xs.length
decreasing_by
  have progress := c.progress valid
  rw [← eq, List.length_append]
  omega

/-- info: 'Anna.Chunks.run_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_exists

variable {c : Code E} {check : Verify} {p q r : Position}
  {xs ys : Bytes} {u v : List Event} {s t z : Tail E}

theorem run_unique (left : Run c check p xs u q s) (right : Run c check p xs v r t) :
    u = v ∧ q = r ∧ s = t := by
  induction left generalizing v r t with
  | pending h =>
    cases right with
    | pending => exact ⟨rfl, rfl, rfl⟩
    | over h' | rejected h' _ | emit h' _ _ _ => cases first_unique h h'
  | over h =>
    cases right with
    | pending h' | rejected h' _ | emit h' _ _ _ => cases first_unique h h'
    | over h' => cases first_unique h h'; exact ⟨rfl, rfl, rfl⟩
  | rejected h bad =>
    cases right with
    | pending h' | over h' => cases first_unique h h'
    | rejected h' _ => cases first_unique h h'; exact ⟨rfl, rfl, rfl⟩
    | emit h' good _ _ => cases first_unique h h'; simp [bad] at good
  | emit h good next _ ih =>
    cases right with
    | pending h' | over h' => cases first_unique h h'
    | rejected h' bad => cases first_unique h h'; simp [bad] at good
    | emit h' _ next' run =>
      cases first_unique h h'
      cases advance_unique next next'
      obtain ⟨rfl, finish⟩ := ih run
      exact ⟨rfl, finish⟩

/-- info: 'Anna.Chunks.run_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_unique

def committed (events : List Event) : Bytes := events.flatMap Prod.snd

/-- Every byte is accounted for, including a header consumed on error
    and bytes following a rejected record. -/
def Ended (code : Code E) (check : Verify) (p : Position) (xs done : Bytes) :
    Tail E → Prop
  | .pending held => done ++ held = xs
  | .over error unread => ∃ w, code.word w (.limit error) ∧ done ++ w ++ unread = xs
  | .corrupt interior => ∃ w rest, code.word w .record ∧ check p w = false ∧
      done ++ w ++ rest = xs ∧ interior = decide (0 < rest.length)

theorem conservation (run : Run c check p xs u q s) :
    Ended c check q xs (committed u) s := by
  induction run with
  | pending => rfl
  | over h => cases h with | found valid eq => exact ⟨_, valid, eq⟩
  | rejected h bad =>
    cases h with | found valid eq => exact ⟨_, _, valid, bad, eq, rfl⟩
  | @emit _ _ w _ _ events _ tail h _ _ _ ih =>
    cases h with
    | found _ eq =>
      rw [← eq]
      have step : ∀ p, committed ((p, w) :: events) = w ++ committed events := fun _ => rfl
      rw [step]
      cases tail <;> simp only [Ended, List.append_assoc] at ih ⊢
      · rw [ih]
      · obtain ⟨header, valid, rest⟩ := ih
        exact ⟨header, valid, by rw [rest]⟩
      · obtain ⟨bad, more, valid, rejected, rest, interior⟩ := ih
        exact ⟨bad, more, valid, rejected, by rw [rest], interior⟩

/-- info: 'Anna.Chunks.conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conservation

theorem positions (run : Run c check p xs u q s) {records bytes : Nat}
    (prior : Positions.Tracks p records bytes) :
    Positions.Tracks q (records + u.length) (bytes + (committed u).length) := by
  induction run generalizing records bytes with
  | pending | over | rejected => exact prior
  | emit _ _ next _ ih =>
    obtain ⟨n, width, step⟩ := next
    obtain ⟨r, advance, ok⟩ := Positions.after_exact prior n
    cases Result.ok.inj (advance.symm.trans step)
    simpa [committed, width, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih ok

/-- info: 'Anna.Chunks.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positions

/-- Unread bytes at a sticky error are returned to the caller. A reader
    discarding after corruption only needs to know whether any byte followed. -/
def Feed (code : Code E) (verify : Verify) (start : Position) (before : Tail E)
    (input : Bytes) (events : List Event) (last : Position) (after_ : Tail E) : Prop :=
  match before with
  | .pending held => Run code verify start (held ++ input) events last after_
  | .over e unread => events = [] ∧ last = start ∧ after_ = .over e (unread ++ input)
  | .corrupt was => events = [] ∧ last = start ∧ after_ = .corrupt (was || decide (0 < input.length))

theorem feed_exists (code : Code E) (verify : Verify) (start : Position)
    (before : Tail E) (input : Bytes) :
    ∃ events last after_, Feed code verify start before input events last after_ := by
  cases before with
  | pending held => exact run_exists code verify start (held ++ input)
  | over | corrupt => exact ⟨_, _, _, rfl, rfl, rfl⟩

/-- info: 'Anna.Chunks.feed_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms feed_exists

theorem feed_unique (left : Feed c check p s xs u q t) (right : Feed c check p s xs v r z) :
    u = v ∧ q = r ∧ t = z := by
  cases s with
  | pending => exact run_unique left right
  | over | corrupt =>
    obtain ⟨rfl, rfl, rfl⟩ := left
    obtain ⟨rfl, rfl, rfl⟩ := right
    exact ⟨rfl, rfl, rfl⟩

/-- info: 'Anna.Chunks.feed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms feed_unique

private theorem extend {w rest : Bytes} {tag : Mark E}
    (first : First c xs (some (w, tag, rest))) (suffix : Bytes) :
    First c (xs ++ suffix) (some (w, tag, rest ++ suffix)) := by
  cases first with
  | found valid eq => exact .found valid (by rw [← List.append_assoc, eq])

private theorem run_append (left : Run c check p xs u q t)
    (right : Feed c check q t ys v r z) :
    Run c check p (xs ++ ys) (u ++ v) r z := by
  induction left with
  | pending => exact right
  | over h =>
    obtain ⟨rfl, rfl, rfl⟩ := right
    exact .over (extend h ys)
  | rejected h bad =>
    obtain ⟨rfl, rfl, rfl⟩ := right
    simpa using Run.rejected (extend h ys) bad
  | emit h good next _ ih => exact .emit (extend h ys) good next (ih right)

/-- Splitting the input preserves the ordered record trace, both counters,
    the partial record, the sticky error suffix and the interior-corruption bit. -/
theorem append (left : Feed c check p s xs u q t) (right : Feed c check q t ys v r z) :
    Feed c check p s (xs ++ ys) (u ++ v) r z := by
  cases s with
  | pending held =>
    rw [Feed, ← List.append_assoc]
    exact run_append left right
  | over | corrupt =>
    obtain ⟨rfl, rfl, rfl⟩ := left
    obtain ⟨rfl, rfl, rfl⟩ := right
    simp [Feed, Bool.or_assoc]

/-- info: 'Anna.Chunks.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms append

theorem split_iff (code : Code E) (verify : Verify) (start : Position)
    (before : Tail E) (a b : Bytes) (events : List Event) (last : Position) (after_ : Tail E) :
    Feed code verify start before (a ++ b) events last after_ ↔
      ∃ left mid state right, Feed code verify start before a left mid state ∧
        Feed code verify mid state b right last after_ ∧ events = left ++ right := by
  constructor
  · intro one
    obtain ⟨left, mid, state, x⟩ := feed_exists code verify start before a
    obtain ⟨right, q, tail, y⟩ := feed_exists code verify mid state b
    obtain ⟨rfl, rfl, rfl⟩ := feed_unique one (append x y)
    exact ⟨left, mid, state, right, x, y, rfl⟩
  · rintro ⟨_, _, _, _, x, y, rfl⟩
    exact append x y

/-- info: 'Anna.Chunks.split_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_iff

end Anna.Chunks
