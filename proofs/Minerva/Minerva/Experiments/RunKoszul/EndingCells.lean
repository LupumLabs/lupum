import Mathlib.Logic.Relation

/-!
# Ending cells of a declared-exchange class

A deterministic partial automaton declares which of its commuting squares may
be used to exchange adjacent events. An ending cell retains the class before
the last event. A terminal exchange gives an edge with its actual base class.
Exchanges earlier in the word preserve the ending cell.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells

universe u v

variable {State : Type u} {Event : Type v}

structure Automaton (State : Type u) (Event : Type v) where
  step : State → Event → Option State
  declared : State → Event → Event → Prop
  symmetric : ∀ {state a b}, declared state a b → declared state b a
  irreflexive : ∀ state event, ¬ declared state event event
  square : ∀ {state a b}, declared state a b → ∃ target,
    (step state a >>= fun next => step next b) = some target ∧
    (step state b >>= fun next => step next a) = some target

def Automaton.execute (A : Automaton State Event) (source : State) : List Event → Option State
  | [] => some source
  | event :: tail => A.step source event >>= fun next => A.execute next tail

/-- Executing a concatenation runs the suffix from the endpoint of the prefix. -/
theorem execute_append (A : Automaton State Event) (source : State)
    (head tail : List Event) :
    A.execute source (head ++ tail) = (A.execute source head >>= fun next => A.execute next tail) := by
  induction head generalizing source with
  | nil => rfl
  | cons event head ih =>
    simp only [List.cons_append, Automaton.execute]
    cases A.step source event <;> simp [ih]

private theorem execute_single (A : Automaton State Event) (source : State) (event : Event) :
    A.execute source [event] = A.step source event := by
  cases h : A.step source event <;> simp [Automaton.execute, h]

variable {A : Automaton State Event} {source : State}

structure Run (A : Automaton State Event) (source : State) where
  word : List Event
  target : State
  executed : A.execute source word = some target

def Run.empty (A : Automaton State Event) (source : State) : Run A source :=
  ⟨[], source, rfl⟩

def Run.snoc (r : Run A source) (event : Event) (target : State)
    (step : A.step r.target event = some target) : Run A source where
  word := r.word ++ [event]
  target := target
  executed := by
    rw [execute_append, r.executed]
    simpa [execute_single] using step

theorem Run.eq_of_word {r s : Run A source} (same : r.word = s.word) : r = s := by
  cases r with
  | mk r target run =>
    cases s with
    | mk s target' run' =>
      change r = s at same
      subst s
      have equal : target = target' := Option.some.inj (run.symm.trans run')
      subst target'
      rfl

private theorem Run.step_of_snoc_word (head r : Run A source) {event : Event}
    (word : r.word = head.word ++ [event]) : A.step head.target event = some r.target := by
  have ran := r.executed
  rw [word, execute_append, head.executed] at ran
  simpa [execute_single] using ran

/-- An executable word ending in `event` has an executable head and an actual final step. -/
theorem Run.exists_snoc (r : Run A source) {head : List Event} {event : Event}
    (word : r.word = head ++ [event]) :
    ∃ p : Run A source, p.word = head ∧ A.step p.target event = some r.target := by
  have ran := r.executed
  rw [word, execute_append] at ran
  cases headResult : A.execute source head with
  | none => simp [headResult] at ran
  | some target => exact ⟨⟨head, target, headResult⟩, rfl,
      by simpa [headResult, execute_single] using ran⟩

inductive Flip (A : Automaton State Event) (source : State) : Run A source → Run A source → Prop
  | swap {r s : Run A source} (head : Run A source) (a b : Event) (tail : List Event)
      (declared : A.declared head.target a b)
      (leftWord : r.word = head.word ++ a :: b :: tail)
      (rightWord : s.word = head.word ++ b :: a :: tail) : Flip A source r s

private theorem Flip.symm {r s : Run A source} (flip : Flip A source r s) : Flip A source s r := by
  cases flip with
  | swap head a b tail declared leftWord rightWord =>
    exact .swap head b a tail (A.symmetric declared) rightWord leftWord

theorem Flip.target_eq {r s : Run A source} (flip : Flip A source r s) : r.target = s.target := by
  cases flip with
  | swap head a b tail declared leftWord rightWord =>
    obtain ⟨target, first, second⟩ := A.square declared
    have firstPair : A.execute head.target [a, b] = some target := by
      simpa [Automaton.execute, execute_single] using first
    have secondPair : A.execute head.target [b, a] = some target := by
      simpa [Automaton.execute, execute_single] using second
    have left := r.executed
    have right := s.executed
    rw [leftWord, execute_append, head.executed] at left
    rw [rightWord, execute_append, head.executed] at right
    change A.execute head.target ([a, b] ++ tail) = some r.target at left
    change A.execute head.target ([b, a] ++ tail) = some s.target at right
    rw [execute_append, firstPair] at left
    rw [execute_append, secondPair] at right
    exact Option.some.inj (left.symm.trans right)

private theorem Flip.length_eq {r s : Run A source} (flip : Flip A source r s) :
    r.word.length = s.word.length := by
  cases flip with
  | swap _ _ _ _ _ leftWord rightWord => simp [leftWord, rightWord]

private theorem Flip.perm {r s : Run A source} (flip : Flip A source r s) : r.word.Perm s.word := by
  cases flip with
  | swap head a b tail _ leftWord rightWord =>
    rw [leftWord, rightWord]
    exact (List.Perm.swap b a tail).append_left head.word

private theorem Flip.append {r s left right : Run A source} (flip : Flip A source r s)
    (suffix : List Event) (hl : left.word = r.word ++ suffix) (hr : right.word = s.word ++ suffix) :
    Flip A source left right := by
  cases flip with
  | swap head a b tail declared leftWord rightWord =>
    exact .swap head a b (tail ++ suffix) declared
      (by simp [hl, leftWord, List.append_assoc]) (by simp [hr, rightWord, List.append_assoc])

abbrev Flips (A : Automaton State Event) (source : State) := Relation.ReflTransGen (Flip A source)

private theorem flips_symm {r s : Run A source} (path : Flips A source r s) : Flips A source s r := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact Relation.ReflTransGen.head step.symm ih

private theorem flips_target_eq {r s : Run A source} (path : Flips A source r s) :
    r.target = s.target := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact ih.trans step.target_eq

theorem flips_length_eq {r s : Run A source} (path : Flips A source r s) :
    r.word.length = s.word.length := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact ih.trans step.length_eq

theorem flips_perm {r s : Run A source} (path : Flips A source r s) : r.word.Perm s.word := by
  induction path with
  | refl => exact .refl _
  | tail _ step ih => exact ih.trans step.perm

private theorem flips_snoc {r s : Run A source} (path : Flips A source r s) (event : Event)
    (target : State) (first : A.step r.target event = some target)
    (last : A.step s.target event = some target) :
    Flips A source (r.snoc event target first) (s.snoc event target last) := by
  induction path with
  | refl => exact .refl
  | @tail middle _ _ flip ih =>
    have previous : A.step middle.target event = some target := flip.target_eq ▸ last
    exact .tail (ih previous) (flip.append [event] rfl rfl)

def runSetoid (A : Automaton State Event) (source : State) : Setoid (Run A source) where
  r := Flips A source
  iseqv := ⟨fun _ => .refl, flips_symm, Relation.ReflTransGen.trans⟩

def RunClass (A : Automaton State Event) (source : State) := Quotient (runSetoid A source)

namespace RunClass

def ofRun (r : Run A source) : RunClass A source := Quotient.mk (runSetoid A source) r

theorem eq_iff_flips {r s : Run A source} :
    ofRun r = ofRun s ↔ Flips A source r s :=
  ⟨Quotient.exact, @Quotient.sound _ (runSetoid A source) _ _⟩

def target (C : RunClass A source) : State := Quotient.lift Run.target (fun _ _ => flips_target_eq) C

def length (C : RunClass A source) : Nat := Quotient.lift (fun r => r.word.length)
  (fun _ _ => flips_length_eq) C

theorem target_ofRun (r : Run A source) : (ofRun r).target = r.target := rfl

theorem length_ofRun (r : Run A source) : (ofRun r).length = r.word.length := rfl

end RunClass

/-- A class has an actual one-step extension, through a given event. -/
def Snoc (head : RunClass A source) (event : Event) (total : RunClass A source) : Prop :=
  ∃ (r : Run A source) (target : State) (step : A.step r.target event = some target),
    RunClass.ofRun r = head ∧ RunClass.ofRun (r.snoc event target step) = total

namespace Snoc

theorem of_word (head total : Run A source) {event : Event}
    (word : total.word = head.word ++ [event]) :
    Snoc (RunClass.ofRun head) event (RunClass.ofRun total) := by
  have step := head.step_of_snoc_word total word
  exact ⟨head, total.target, step, rfl, congrArg RunClass.ofRun (Run.eq_of_word word.symm)⟩

theorem target {head total : RunClass A source} {event : Event} (append : Snoc head event total) :
    A.step head.target event = some total.target := by
  obtain ⟨run, target, step, rfl, rfl⟩ := append
  exact step

theorem length {head total : RunClass A source} {event : Event} (append : Snoc head event total) :
    total.length = head.length + 1 := by
  obtain ⟨run, target, step, rfl, rfl⟩ := append
  simp [RunClass.length_ofRun, Run.snoc]

theorem functional {head first second : RunClass A source} {event : Event}
    (firstStep : Snoc head event first) (secondStep : Snoc head event second) : first = second := by
  obtain ⟨left, target, firstStep, rfl, rfl⟩ := firstStep
  obtain ⟨right, target', secondStep, baseEq, rfl⟩ := secondStep
  have path := RunClass.eq_iff_flips.mp baseEq.symm
  have sameTarget : target = target' := by
    have equal := firstStep
    rw [flips_target_eq path] at equal
    exact Option.some.inj (equal.symm.trans secondStep)
  subst target'
  exact RunClass.eq_iff_flips.mpr (flips_snoc path event target firstStep secondStep)

/-- Any representative of the head has the same actual extension. -/
theorem of_representative {head total : RunClass A source} {event : Event} {run : Run A source}
    (append : Snoc head event total) (represents : RunClass.ofRun run = head) :
    ∃ step : A.step run.target event = some total.target,
      RunClass.ofRun (run.snoc event total.target step) = total := by
  have same : run.target = head.target := congrArg RunClass.target represents
  have step : A.step run.target event = some total.target := same.symm ▸ append.target
  exact ⟨step, functional ⟨run, total.target, step, represents, rfl⟩ append⟩

/-- A successful step from the actual class target extends the class. -/
theorem exists_of_step {head : RunClass A source} {event : Event} {next : State}
    (step : A.step head.target event = some next) :
    ∃ total : RunClass A source, Snoc head event total ∧ total.target = next := by
  obtain ⟨base, represents⟩ := Quotient.exists_rep head
  change RunClass.ofRun base = head at represents
  have target : base.target = head.target := congrArg RunClass.target represents
  have actual : A.step base.target event = some next := target.symm ▸ step
  exact ⟨RunClass.ofRun (base.snoc event next actual), ⟨base, next, actual, represents, rfl⟩, rfl⟩

/-- A declared square identifies the two actual two-event extensions of a class. -/
theorem exchange {head left right total : RunClass A source} {a b : Event}
    (first : Snoc head a left) (second : Snoc left b total) (other : Snoc head b right)
    (declared : A.declared head.target a b) : Snoc right a total := by
  obtain ⟨top, firstOrder, secondOrder⟩ := A.square declared
  have topEq : total.target = top := Option.some.inj (by
    simpa [first.target, second.target] using firstOrder)
  have afterOther : A.step right.target a = some total.target := by
    simpa [other.target, ← topEq] using secondOrder
  obtain ⟨base, represents⟩ := Quotient.exists_rep head
  change RunClass.ofRun base = head at represents
  obtain ⟨leftStep, leftEq⟩ := first.of_representative represents
  obtain ⟨leftFinish, totalEq⟩ := second.of_representative leftEq
  obtain ⟨rightStep, rightEq⟩ := other.of_representative represents
  let leftRun := (base.snoc a left.target leftStep).snoc b total.target leftFinish
  let rightHead := base.snoc b right.target rightStep
  let rightRun := rightHead.snoc a total.target afterOther
  have baseTarget : base.target = head.target := congrArg RunClass.target represents
  have flip : Flip A source leftRun rightRun :=
    .swap base a b [] (baseTarget.symm ▸ declared)
      (by simp [leftRun, Run.snoc, List.append_assoc])
      (by simp [rightRun, rightHead, Run.snoc, List.append_assoc])
  have same := RunClass.eq_iff_flips.mpr (.single flip)
  exact ⟨rightHead, total.target, afterOther, rightEq, same.symm.trans totalEq⟩

end Snoc

/-- An occurrence of a final event together with its actual prefix class. -/
structure EndingCell (total : RunClass A source) where
  head : RunClass A source
  event : Event
  snoc : Snoc head event total

namespace EndingCell

theorem ext {total : RunClass A source} {x y : EndingCell total} (head : x.head = y.head)
    (event : x.event = y.event) : x = y := by
  cases x
  cases y
  cases head
  cases event
  rfl

/-- The run has an actual prefix in the cell's head class followed by its last event. -/
def RealizedBy {total : RunClass A source} (cell : EndingCell total) (run : Run A source) :
    Prop := ∃ head : Run A source, RunClass.ofRun head = cell.head ∧
      run.word = head.word ++ [cell.event]

theorem class_eq_of_realized {total : RunClass A source} {cell : EndingCell total} {run : Run A source}
    (realizes : cell.RealizedBy run) : RunClass.ofRun run = total := by
  obtain ⟨head, headEq, word⟩ := realizes
  exact Snoc.functional (headEq ▸ Snoc.of_word head run word) cell.snoc

private theorem some_snoc_eq {p q : List Event} {a b : Event} (h : p ++ [a] = q ++ [b]) :
    p = q ∧ a = b := by
  have last := congrArg List.getLast? h
  simp only [List.getLast?_concat, Option.some.injEq] at last
  subst b
  exact ⟨List.append_cancel_right h, rfl⟩

private theorem realized_unique {total : RunClass A source} {x y : EndingCell total}
    {run : Run A source} (left : x.RealizedBy run) (right : y.RealizedBy run) : x = y := by
  obtain ⟨p, hp, wp⟩ := left
  obtain ⟨q, hq, wq⟩ := right
  obtain ⟨heads, labels⟩ := some_snoc_eq (wp.symm.trans wq)
  exact ext (hp.symm.trans (congrArg RunClass.ofRun (Run.eq_of_word heads) |>.trans hq)) labels

private theorem exists_realized {total : RunClass A source} {run : Run A source}
    (classEq : RunClass.ofRun run = total) (nonempty : run.word ≠ []) :
    ∃ cell : EndingCell total, cell.RealizedBy run := by
  let event := run.word.getLast nonempty
  have word : run.word = run.word.dropLast ++ [event] := (List.dropLast_concat_getLast nonempty).symm
  obtain ⟨head, before, _⟩ := run.exists_snoc word
  have split : run.word = head.word ++ [event] := by simpa [before] using word
  exact ⟨⟨RunClass.ofRun head, event, classEq ▸ Snoc.of_word head run split⟩, head, rfl, split⟩

theorem nonempty_iff_length_pos (total : RunClass A source) :
    Nonempty (EndingCell total) ↔ 0 < total.length := by
  constructor
  · rintro ⟨cell⟩
    rw [cell.snoc.length]
    omega
  · induction total using Quotient.inductionOn with
    | _ run =>
      intro positive
      have nonempty : run.word ≠ [] := by
        intro nil
        have : 0 < run.word.length := positive
        simp [nil] at this
      obtain ⟨cell, _⟩ := exists_realized rfl nonempty
      exact ⟨cell⟩

end EndingCell

/-- An edge remembers the common prefix class of its declared terminal square. -/
structure EndingEdge {total : RunClass A source} (left right : EndingCell total) where
  base : RunClass A source
  leftPrefix : Snoc base right.event left.head
  rightPrefix : Snoc base left.event right.head
  declared : A.declared base.target right.event left.event

namespace EndingEdge

def reverse {total : RunClass A source} {left right : EndingCell total} (edge : EndingEdge left right) :
    EndingEdge right left := ⟨edge.base, edge.rightPrefix, edge.leftPrefix, A.symmetric edge.declared⟩

theorem events_ne {total : RunClass A source} {left right : EndingCell total}
    (edge : EndingEdge left right) : left.event ≠ right.event := by
  intro same
  have declared := edge.declared
  rw [same] at declared
  exact A.irreflexive _ _ declared

theorem common_actual_target {total : RunClass A source} {left right : EndingCell total}
    (edge : EndingEdge left right) :
    (A.step edge.base.target right.event >>= fun next => A.step next left.event) = some total.target ∧
    (A.step edge.base.target left.event >>= fun next => A.step next right.event) = some total.target := by
  simp [edge.leftPrefix.target, edge.rightPrefix.target, left.snoc.target, right.snoc.target]

/-- Every edge is realized by a terminal flip over a common representative of its base. -/
theorem realized {total : RunClass A source} {left right : EndingCell total}
    (edge : EndingEdge left right) :
    ∃ base r s : Run A source, RunClass.ofRun base = edge.base ∧
      r.word = base.word ++ [right.event, left.event] ∧
      s.word = base.word ++ [left.event, right.event] ∧
      Flip A source r s ∧ left.RealizedBy r ∧ right.RealizedBy s := by
  obtain ⟨base, baseEq⟩ := Quotient.exists_rep edge.base
  change RunClass.ofRun base = edge.base at baseEq
  obtain ⟨firstStep, firstEq⟩ := edge.leftPrefix.of_representative baseEq
  obtain ⟨secondStep, secondEq⟩ := edge.rightPrefix.of_representative baseEq
  obtain ⟨leftStep, _⟩ := left.snoc.of_representative firstEq
  obtain ⟨rightStep, _⟩ := right.snoc.of_representative secondEq
  let first := base.snoc right.event left.head.target firstStep
  let second := base.snoc left.event right.head.target secondStep
  let r := first.snoc left.event total.target leftStep
  let s := second.snoc right.event total.target rightStep
  have leftWord : r.word = base.word ++ [right.event, left.event] := by
    simp [r, first, Run.snoc, List.append_assoc]
  have rightWord : s.word = base.word ++ [left.event, right.event] := by
    simp [s, second, Run.snoc, List.append_assoc]
  have baseTarget : base.target = edge.base.target := congrArg RunClass.target baseEq
  have declared : A.declared base.target right.event left.event := baseTarget.symm ▸ edge.declared
  exact ⟨base, r, s, baseEq, leftWord, rightWord,
    .swap base right.event left.event [] declared leftWord rightWord,
    ⟨first, firstEq, rfl⟩, ⟨second, secondEq, rfl⟩⟩

end EndingEdge

/-- A flip before the last event keeps its ending cell. A terminal flip witnesses an edge. -/
theorem flip_projects {total : RunClass A source} {r s : Run A source}
    {left right : EndingCell total} (flip : Flip A source r s) (rEnding : left.RealizedBy r)
    (sEnding : right.RealizedBy s) : left = right ∨ Nonempty (EndingEdge left right) := by
  obtain ⟨rHead, rClass, rWord⟩ := rEnding
  obtain ⟨sHead, sClass, sWord⟩ := sEnding
  cases flip with
  | swap head a b tail declared leftWord rightWord =>
    by_cases empty : tail = []
    · subst tail
      have leftSplit : r.word = (head.word ++ [a]) ++ [b] := by
        simpa [List.append_assoc] using leftWord
      have rightSplit : s.word = (head.word ++ [b]) ++ [a] := by
        simpa [List.append_assoc] using rightWord
      obtain ⟨leftHead, leftLabel⟩ := EndingCell.some_snoc_eq (rWord.symm.trans leftSplit)
      obtain ⟨rightHead, rightLabel⟩ := EndingCell.some_snoc_eq (sWord.symm.trans rightSplit)
      exact .inr ⟨⟨RunClass.ofRun head,
        by simpa only [rightLabel, rClass] using Snoc.of_word head rHead leftHead,
        by simpa only [leftLabel, sClass] using Snoc.of_word head sHead rightHead,
        by simpa only [rightLabel, leftLabel, RunClass.target_ofRun] using declared⟩⟩
    · let event := tail.getLast empty
      have split : tail = tail.dropLast ++ [event] := (List.dropLast_concat_getLast empty).symm
      have leftSplit : r.word = (head.word ++ a :: b :: tail.dropLast) ++ [event] := by
        rw [leftWord, List.append_assoc]
        simpa only [List.cons_append] using congrArg (fun rest => head.word ++ a :: b :: rest) split
      have rightSplit : s.word = (head.word ++ b :: a :: tail.dropLast) ++ [event] := by
        rw [rightWord, List.append_assoc]
        simpa only [List.cons_append] using congrArg (fun rest => head.word ++ b :: a :: rest) split
      obtain ⟨leftHead, leftLabel⟩ := EndingCell.some_snoc_eq (rWord.symm.trans leftSplit)
      obtain ⟨rightHead, rightLabel⟩ := EndingCell.some_snoc_eq (sWord.symm.trans rightSplit)
      have exchange : Flip A source rHead sHead :=
        .swap head a b tail.dropLast declared leftHead rightHead
      have same := RunClass.eq_iff_flips.mpr (.single exchange)
      exact .inl (EndingCell.ext (rClass.symm.trans (same.trans sClass)) (leftLabel.trans rightLabel.symm))

private theorem walk_projects {total : RunClass A source} {r s : Run A source}
    (path : Flips A source r s)
    {left right : EndingCell total} (first : left.RealizedBy r) (last : right.RealizedBy s) :
    Relation.ReflTransGen (fun p q => Nonempty (EndingEdge p q)) left right := by
  induction path generalizing right with
  | refl =>
    cases EndingCell.realized_unique first last
    exact .refl
  | @tail middle _ path flip ih =>
    have middleClass := (RunClass.eq_iff_flips.mpr path).symm.trans
      (EndingCell.class_eq_of_realized first)
    have nonempty : middle.word ≠ [] := by
      obtain ⟨head, _, word⟩ := last
      have sameLength := flip.length_eq
      rw [word] at sameLength
      intro nil
      simp [nil] at sameLength
    obtain ⟨cell, middleEnding⟩ := EndingCell.exists_realized middleClass nonempty
    have prior := ih middleEnding
    rcases flip_projects flip middleEnding last with same | edge
    · cases same
      exact prior
    · exact .tail prior edge

/-- The actual ending cells of a class are connected by its terminal exchanges. -/
theorem ending_connected {total : RunClass A source} (left right : EndingCell total) :
    Relation.ReflTransGen (fun p q => Nonempty (EndingEdge p q)) left right := by
  obtain ⟨r, rTarget, rStep, rHead, rClass⟩ := left.snoc
  obtain ⟨s, sTarget, sStep, sHead, sClass⟩ := right.snoc
  have path := RunClass.eq_iff_flips.mp (rClass.trans sClass.symm)
  exact walk_projects path ⟨r, rHead, rfl⟩ ⟨s, sHead, rfl⟩

/-- At most one ending cell per event in the given class. -/
def UniqueEndingLabels (total : RunClass A source) : Prop :=
  ∀ ⦃x y : EndingCell total⦄, x.event = y.event → x = y

namespace EndingEdge

/-- At a fixed incident cell the other label determines the square's base, provided its
prefix class has unique ending labels. -/
theorem base_eq_of_event_eq {total : RunClass A source} {left right right' : EndingCell total}
    (unique : UniqueEndingLabels left.head) (first : EndingEdge left right)
    (second : EndingEdge left right') (same : right.event = right'.event) : first.base = second.base := by
  let x : EndingCell left.head := ⟨first.base, right.event, first.leftPrefix⟩
  let y : EndingCell left.head := ⟨second.base, right'.event, second.leftPrefix⟩
  exact congrArg EndingCell.head (unique (x := x) (y := y) same)

/-- Incident edges lead to at most one neighboring cell for each event, using uniqueness
only in the class one step shorter. -/
theorem neighbor_eq_of_event_eq {total : RunClass A source} {left right right' : EndingCell total}
    (unique : UniqueEndingLabels left.head) (first : EndingEdge left right)
    (second : EndingEdge left right') (same : right.event = right'.event) : right = right' := by
  have base := first.base_eq_of_event_eq unique second same
  have next : Snoc first.base left.event right'.head := base.symm ▸ second.rightPrefix
  exact EndingCell.ext (first.rightPrefix.functional next) same

theorem eq_of_unique {total : RunClass A source} {left right : EndingCell total}
    (unique : UniqueEndingLabels left.head) (first second : EndingEdge left right) : first = second := by
  have base := first.base_eq_of_event_eq unique second rfl
  cases first
  cases second
  cases base
  rfl

end EndingEdge

end Minerva.Experiments.RunKoszul.EndingCells

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Run.eq_of_word' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Run.eq_of_word

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Flip.target_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Flip.target_eq

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.flips_length_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.flips_length_eq

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.flips_perm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.flips_perm

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.RunClass.eq_iff_flips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.RunClass.eq_iff_flips

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.RunClass.target_ofRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.RunClass.target_ofRun

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.RunClass.length_ofRun' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.RunClass.length_ofRun

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Snoc.of_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Snoc.of_word

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Snoc.target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Snoc.target

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Snoc.length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Snoc.length

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Snoc.functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Snoc.functional

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Snoc.of_representative' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Snoc.of_representative

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Snoc.exists_of_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Snoc.exists_of_step

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Snoc.exchange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Snoc.exchange

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.EndingCell.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.EndingCell.ext

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.EndingCell.class_eq_of_realized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.EndingCell.class_eq_of_realized

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.EndingCell.nonempty_iff_length_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.EndingCell.nonempty_iff_length_pos

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.events_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.events_ne

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.common_actual_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.common_actual_target

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.realized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.realized

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.flip_projects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.flip_projects

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ending_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.ending_connected

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.base_eq_of_event_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.base_eq_of_event_eq

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.neighbor_eq_of_event_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.neighbor_eq_of_event_eq

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.eq_of_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.EndingEdge.eq_of_unique
