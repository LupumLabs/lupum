import Minerva.Verification.DotMapRekeyDisplay

/-! A destructive read merges a message before observing the key. A sweep
inspects the remaining candidates, offers the first and then drops it
permanently. A live sibling later in the sweep can hide either read. -/

noncomputable section

namespace Minerva.Verification.DotMapRekey.Display

open scoped Classical

variable {D : Type}

/-- The initial receiver has at most the advertised number of live dots.
This imposes no bound on its removal set or on later deliveries. -/
def lives [Fintype D] (s : State D) : Finset D :=
  Finset.univ.filter fun d => s d = live

@[simp] theorem mem_lives [Fintype D] {s : State D} {d : D} :
    d ∈ lives s ↔ s d = live := by simp [lives]

/-- Each cumulative frame records *all* earlier deliveries on this copy. -/
def cuts (q : State D) : List (State D) → List (State D)
  | [] => []
  | m :: ms => merge q m :: cuts (merge q m) ms

def bit (s q : State D) : Bool := decide (Shows s q)

def transcript (s : State D) : List (State D) → List Bool
  | [] => []
  | m :: ms => decide (Present (merge s m)) :: transcript (merge s m) ms

theorem combine (s q r : State D) :
    merge (merge s q) r = merge s (merge q r) := by
  funext d
  unfold merge
  cases s d <;> cases q d <;> cases r d <;> rfl

@[simp] theorem merge_empty (s : State D) : merge s empty = s := by
  funext d
  unfold merge empty
  cases s d <;> rfl

/-- The receiver itself is updated in place. Only the proof factors out
the initial state. -/
theorem transcript_eq (s q : State D) (ms : List (State D)) :
    transcript (merge s q) ms = (cuts q ms).map (bit s) := by
  induction ms generalizing q with
  | nil => rfl
  | cons m ms ih =>
    simp only [transcript, cuts, combine, List.map_cons, ih]
    rfl

/-- Remove everything outside a suffix. With `offer` set, also offer its
first dot. The next suffix will suppress it, including on replay. -/
def mask (ds : List D) (d : D) (offer : Bool) : State D :=
  fun e => if offer ∧ e = d then live else if e ∈ ds then .unseen else .removed

def sweep : List D → List (State D)
  | [] => []
  | d :: ds => mask (d :: ds) d false :: mask (d :: ds) d true :: sweep ds

theorem length_sweep (ds : List D) : (sweep ds).length = 2 * ds.length := by
  induction ds <;> simp_all [sweep]
  omega

/-- These probes are already cumulative. They require no reset between
the two reads of a dot or between successive dots. -/
theorem cuts_sweep {ds : List D} (nodup : ds.Nodup) (q : State D)
    (clear : ∀ e ∈ ds, q e = .unseen) : cuts q (sweep ds) = sweep ds := by
  induction ds generalizing q with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nodup
    have first : merge q (mask (d :: ds) d false) = mask (d :: ds) d false := by
      funext e
      by_cases mem : e ∈ d :: ds
      · simp only [merge, clear e mem, Cell.merge]
      · unfold merge
        simp only [mask, Bool.false_eq_true, false_and, if_false, if_neg mem]
        cases q e <;> rfl
    have second : merge (mask (d :: ds) d false) (mask (d :: ds) d true) =
        mask (d :: ds) d true := by
      funext e
      by_cases eq : e = d
      · subst e
        simp [merge, mask, Cell.merge]
      · by_cases mem : e ∈ ds <;> simp [merge, mask, eq, mem, Cell.merge]
    simp only [sweep, cuts, first, second]
    rw [ih nodup]
    intro e mem
    have ne : e ≠ d := fun eq => fresh (eq ▸ mem)
    simp [mask, ne, mem]

theorem read_sweep (s : State D) {ds : List D} (nodup : ds.Nodup) :
    transcript s (sweep ds) = (sweep ds).map (bit s) := by
  simpa only [merge_empty, cuts_sweep nodup empty (fun _ _ => rfl)] using
    transcript_eq s empty (sweep ds)

private theorem silent (s : State D) (d : D) (ds : List D) :
    Shows s (mask (d :: ds) d false) ↔ ∃ e ∈ d :: ds, s e = live := by
  constructor
  · rintro ⟨e, h⟩
    by_cases mem : e ∈ d :: ds
    · refine ⟨e, mem, ?_⟩
      cases he : s e <;> simp [merge, mask, mem, he, Cell.merge, live] at h ⊢
    · unfold merge at h
      simp only [mask, Bool.false_eq_true, false_and, if_false, if_neg mem] at h
      cases he : s e <;> simp [he, Cell.merge, live] at h
  · rintro ⟨e, mem, h⟩
    exact ⟨e, by simp only [merge, mask, Bool.false_eq_true, false_and, if_false, if_pos mem,
      h, Cell.merge]⟩

private theorem head_bit (s : State D) (d : D) {ds : List D}
    (quiet : ∀ e ∈ ds, s e ≠ live) (offer : Bool) :
    Shows s (mask (d :: ds) d offer) ↔
      (s d).merge (if offer then live else .unseen) = live := by
  constructor
  · rintro ⟨e, h⟩
    by_cases eq : e = d
    · subst e
      simpa [merge, mask] using h
    · by_cases mem : e ∈ ds
      · have ne := quiet e mem
        cases he : s e <;> simp [he, merge, mask, mem, eq, Cell.merge, live] at h ne
      · cases he : s e <;> simp [he, merge, mask, mem, eq, Cell.merge, live] at h
  · intro h
    exact ⟨d, by simpa [merge, mask] using h⟩

/-- Equality of rows determines the entire suffix after the last live dot,
including that dot. If no dot starts live the row determines every cell. -/
theorem sweep_recovers {a b : State D} {ds : List D}
    (same : (sweep ds).map (bit a) = (sweep ds).map (bit b))
    {before after : List D} {d : D} (split : ds = before ++ d :: after)
    (quiet : ∀ e ∈ after, a e ≠ live) : a d = b d := by
  subst ds
  induction before with
  | cons e es ih =>
    simp only [List.cons_append, sweep, List.map_cons, List.cons.injEq] at same
    exact ih same.2.2
  | nil =>
    simp only [List.nil_append, sweep, List.map_cons, List.cons.injEq] at same
    have other : ∀ e ∈ after, b e ≠ live := by
      cases after with
      | nil => simp
      | cons f fs =>
        have next := same.2.2
        simp only [sweep, List.map_cons, List.cons.injEq, bit, decide_eq_decide] at next
        intro e mem held
        obtain ⟨g, hg, visible⟩ := (silent a f fs).mp
          (next.1.mpr ((silent b f fs).mpr ⟨e, mem, held⟩))
        exact quiet g hg visible
    obtain ⟨one, two, _⟩ := same
    simp only [bit, decide_eq_decide, head_bit a d quiet, head_bit b d other] at one two
    cases ha : a d <;> cases hb : b d <;> simp [ha, hb, Cell.merge, live] at one two ⊢
    exact Subsingleton.elim _ _

end Minerva.Verification.DotMapRekey.Display

/-- info: 'Minerva.Verification.DotMapRekey.Display.mem_lives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.mem_lives

/-- info: 'Minerva.Verification.DotMapRekey.Display.combine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.combine

/-- info: 'Minerva.Verification.DotMapRekey.Display.merge_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.merge_empty

/-- info: 'Minerva.Verification.DotMapRekey.Display.transcript_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.transcript_eq

/-- info: 'Minerva.Verification.DotMapRekey.Display.length_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.length_sweep

/-- info: 'Minerva.Verification.DotMapRekey.Display.cuts_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.cuts_sweep

/-- info: 'Minerva.Verification.DotMapRekey.Display.read_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.read_sweep

/-- info: 'Minerva.Verification.DotMapRekey.Display.sweep_recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.sweep_recovers
