import Minerva.Experiments.RunKoszul.PrefixReachability

/-!
# Viable contexts of named events

For histories whose inventory has distinct names, the context of a marker is
the set of names strictly before it. On a product of chains this set is the
progress ideal immediately before the marker. An edge in the projected graph
must be witnessed by a declared flip between complete histories. Different
edges in a projected path can use different histories.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.MarkerLifting

universe u v

variable {State : Type u} {Event : Type v} [DecidableEq Event]
variable {A : Automaton State Event} {source target : State} {names : List Event}

/-- The full named predecessor set at the first occurrence of the marker. -/
def before (marker : Event) (word : List Event) : Finset Event :=
  (word.takeWhile (fun event => event != marker)).toFinset

private theorem before_cons_of_ne {head marker : Event} (different : head ≠ marker)
    (tail : List Event) : before marker (head :: tail) = insert head (before marker tail) := by
  simp [before, different]

private theorem fresh_before {head marker : Event} {tail : List Event} (fresh : head ∉ tail) :
    head ∉ before marker tail :=
  fun member => fresh (List.takeWhile_subset _ (List.mem_toFinset.mp member))

/-- The simultaneous exact contexts recover a word with a fixed inventory of distinct names. -/
theorem word_eq_of_before_eq {left right : List Event} (distinct : left.Nodup)
    (sameNames : left.Perm right)
    (agree : ∀ e ∈ left, before e left = before e right) : left = right := by
  induction left generalizing right with
  | nil => exact sameNames.nil_eq
  | cons head left ih =>
    cases right with
    | nil => exact False.elim (by simpa using sameNames.length_eq)
    | cons next right =>
      have heads : head = next := by
        by_contra different
        have equal := agree head (by simp)
        rw [before_cons_of_ne (Ne.symm different)] at equal
        have impossible : next ∈ before head (head :: left) :=
          equal ▸ Finset.mem_insert_self next _
        simp [before] at impossible
      subst next
      have leftFresh := (List.nodup_cons.mp distinct).1
      have rightFresh := (List.nodup_cons.mp (sameNames.nodup_iff.mp distinct)).1
      refine congrArg (head :: ·) (ih (List.nodup_cons.mp distinct).2 sameNames.cons_inv ?_)
      intro marker member
      have different : head ≠ marker := fun h => leftFresh (h ▸ member)
      have equal := agree marker (List.mem_cons_of_mem _ member)
      rw [before_cons_of_ne different, before_cons_of_ne different] at equal
      have erased := congrArg (fun s : Finset Event => s.erase head) equal
      simpa only [Finset.erase_insert (fresh_before leftFresh),
        Finset.erase_insert (fresh_before rightFresh)] using erased

/-- A complete run executes the specified inventory of distinct names and reaches the specified endpoint. -/
def Complete (target : State) (names : List Event) (run : Run A source) : Prop :=
  run.target = target ∧ run.word.Perm names ∧ names.Nodup

omit [DecidableEq Event] in
theorem Complete.of_flips {run next : Run A source} (complete : Complete target names run)
    (path : Flips A source run next) : Complete target names next := by
  have same := congrArg RunClass.target (RunClass.eq_iff_flips.mpr path)
  exact ⟨same.symm.trans complete.1, (flips_perm path).symm.trans complete.2.1, complete.2.2⟩

/-- Both contexts belong to actual complete runs related by one declared exchange. -/
def Edge (A : Automaton State Event) (source target : State) (names : List Event)
    (marker : Event) (left right : Finset Event) : Prop :=
  marker ∈ names ∧ ∃ r s : Run A source, Complete target names r ∧ Complete target names s ∧
    Flip A source r s ∧ before marker r.word = left ∧ before marker s.word = right

/-- The context occurs at the named marker in a complete run. -/
def Viable (A : Automaton State Event) (source target : State) (names : List Event)
    (marker : Event) (context : Finset Event) : Prop :=
  marker ∈ names ∧ ∃ r : Run A source, Complete target names r ∧ before marker r.word = context

/-- A projected path starts at a viable context, even when it has no edges. -/
def Connected (A : Automaton State Event) (source target : State) (names : List Event)
    (marker : Event) (left right : Finset Event) : Prop :=
  Viable A source target names marker left ∧
    Relation.ReflTransGen (Edge A source target names marker) left right

/-- Flips preserve every marker component, even when declarations depend on state. -/
theorem flips_project {r s : Run A source} (complete : Complete target names r)
    (path : Flips A source r s) (marker : Event) (named : marker ∈ names) :
    Connected A source target names marker (before marker r.word) (before marker s.word) := by
  refine ⟨⟨named, r, complete, rfl⟩, ?_⟩
  induction path with
  | refl => exact .refl
  | tail path flip ih =>
    exact .tail ih ⟨named, _, _, complete.of_flips path, complete.of_flips (.tail path flip),
      flip, rfl, rfl⟩

variable (A : Automaton State Event) [DecidableEq State]
variable [∀ state a b, Decidable (A.declared state a b)]
variable (source target : State) (names : List Event) (marker : Event)

/-- Check the actual source word, its inventory and endpoint, and the declared
swap at its indicated position. Only the marker context is passed to the next step. -/
def checkStep (context : Finset Event) (witness : List Event × Nat) : Option (Finset Event) :=
  if A.execute source witness.1 = some target ∧
      witness.1.Perm names ∧ names.Nodup ∧ marker ∈ names ∧ before marker witness.1 = context then
    (PrefixReachability.swapAt A source witness.2 witness.1).map (before marker)
  else none

theorem checkStep_sound {context next : Finset Event} {witness : List Event × Nat}
    (checked : checkStep A source target names marker context witness = some next) :
    Edge A source target names marker context next := by
  unfold checkStep at checked
  split at checked
  next h =>
    obtain ⟨word, swapped, equal⟩ := Option.map_eq_some_iff.mp checked
    let r : Run A source := ⟨witness.1, target, h.1⟩
    have full : Complete target names r := ⟨rfl, h.2.1, h.2.2.1⟩
    obtain ⟨s, newWord, flip⟩ := PrefixReachability.swapAt_sound (run := r) swapped
    exact ⟨h.2.2.2.1, r, s, full, full.of_flips (.single flip), flip, h.2.2.2.2, newWord ▸ equal⟩
  next => contradiction

private def replayWalk (context : Finset Event) : List (List Event × Nat) → Option (Finset Event)
  | [] => some context
  | witness :: rest => do
    let middle ← checkStep A source target names marker context witness
    replayWalk middle rest

private theorem replayWalk_sound {context next : Finset Event} {witnesses : List (List Event × Nat)}
    (checked : replayWalk A source target names marker context witnesses = some next) :
    Relation.ReflTransGen (Edge A source target names marker) context next := by
  induction witnesses generalizing context with
  | nil =>
    change some context = some next at checked
    obtain rfl := Option.some.inj checked
    exact .refl
  | cons witness rest ih =>
    cases hop : checkStep A source target names marker context witness with
    | none => simp [replayWalk, hop] at checked
    | some middle =>
      exact (ih (by simpa [replayWalk, hop] using checked)).head
        (checkStep_sound A source target names marker hop)

/-- Check the starting word and then replay an independent complete flip witness for each edge. -/
def checkWalk (start : List Event) (witnesses : List (List Event × Nat)) : Option (Finset Event) :=
  if A.execute source start = some target ∧ start.Perm names ∧ names.Nodup ∧ marker ∈ names then
    replayWalk A source target names marker (before marker start) witnesses
  else none

theorem checkWalk_sound {start : List Event} {next : Finset Event} {witnesses : List (List Event × Nat)}
    (checked : checkWalk A source target names marker start witnesses = some next) :
    Connected A source target names marker (before marker start) next := by
  unfold checkWalk at checked
  split at checked
  next h =>
    let r : Run A source := ⟨start, target, h.1⟩
    exact ⟨⟨h.2.2.2, r, ⟨rfl, h.2.1, h.2.2.1⟩, rfl⟩,
      replayWalk_sound A source target names marker checked⟩
  next => contradiction

end Minerva.Experiments.RunKoszul.EndingCells.MarkerLifting

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLifting.word_eq_of_before_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLifting.word_eq_of_before_eq

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLifting.flips_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLifting.flips_project

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLifting.checkWalk_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLifting.checkWalk_sound
