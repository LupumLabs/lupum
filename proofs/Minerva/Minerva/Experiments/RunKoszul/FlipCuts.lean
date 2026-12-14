import Minerva.Experiments.RunKoszul.EndingCells
import Init.Data.List.Scan.Lemmas

/-!
# Prefix-state caches for declared exchanges

Cut `i` records execution of the first `i` events, including the source at
zero. A declared flip at position `i` leaves every cut except `i + 1` in
place. Read the old cut at `i` and step the event moved to the left to
repair the cache.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells

universe u v

variable {State : Type u} {Event : Type v}

private def advance (A : Automaton State Event) (state : Option State) (event : Event) :
    Option State :=
  state >>= fun current => A.step current event

private theorem foldl_advance (A : Automaton State Event) (state : Option State)
    (word : List Event) :
    word.foldl (advance A) state = (state >>= fun current => A.execute current word) := by
  induction word generalizing state with
  | nil => cases state <;> rfl
  | cons event word ih =>
    rw [List.foldl_cons, ih]
    cases state <;> rfl

/-- Compute all cut states in one scan. A failed prefix and every extension
of it have state `none`. -/
def cutStates (A : Automaton State Event) (source : State) (word : List Event) :
    Array (Option State) :=
  (word.scanl (advance A) (some source)).toArray

theorem cutStates_getElem? (A : Automaton State Event) (source : State)
    (word : List Event) (cut : Nat) :
    (cutStates A source word)[cut]? =
      if cut ≤ word.length then some (A.execute source (word.take cut)) else none := by
  simp [cutStates, List.getElem?_scanl, foldl_advance]

/-- Repair the cache after an accepted flip. The caller supplies the
event which moves left and has already checked the declaration. -/
def repairCut (A : Automaton State Event) (states : Array (Option State))
    (position : Nat) (newFirst : Event) : Array (Option State) :=
  states.setIfInBounds (position + 1) (advance A states[position]?.join newFirst)

private theorem scanl_swap_set (A : Automaton State Event) (state : Option State)
    (head tail : List Event) {base : State} {a b : Event}
    (reaches : head.foldl (advance A) state = some base)
    (declared : A.declared base a b) :
    ((head ++ a :: b :: tail).scanl (advance A) state).set (head.length + 1)
        (A.step base b) =
      (head ++ b :: a :: tail).scanl (advance A) state := by
  induction head generalizing state with
  | nil =>
    have eq : state = some base := reaches
    subst state
    obtain ⟨target, left, right⟩ := A.square declared
    simp [advance, left, right]
  | cons event head ih =>
    simp only [List.cons_append, List.scanl_cons, List.length_cons, Nat.succ_add,
      List.set_cons_succ]
    exact congrArg (List.cons state) (ih (advance A state event) reaches)

theorem repairCut_eq_cutStates_of_declared {A : Automaton State Event} {source : State}
    (head : Run A source) {a b : Event} (tail : List Event)
    (declared : A.declared head.target a b) :
    repairCut A (cutStates A source (head.word ++ a :: b :: tail)) head.word.length b =
      cutStates A source (head.word ++ b :: a :: tail) := by
  have base : (cutStates A source (head.word ++ a :: b :: tail))[head.word.length]? =
      some (some head.target) := by
    rw [cutStates_getElem?]
    rw [if_pos (by rw [List.length_append]; exact Nat.le_add_right _ _), List.take_left,
      head.executed]
  rw [repairCut, base]
  change ((cutStates A source (head.word ++ a :: b :: tail)).setIfInBounds
    (head.word.length + 1) (A.step head.target b)) = _
  apply Array.toList_inj.mp
  simp only [Array.toList_setIfInBounds, cutStates, List.toList_toArray]
  exact scanl_swap_set A (some source) head.word tail
    (by simpa [foldl_advance] using head.executed) declared

theorem cutStates_stable_off_middle {A : Automaton State Event} {source : State}
    (head : Run A source) {a b : Event} (tail : List Event)
    (declared : A.declared head.target a b) {cut : Nat} (other : cut ≠ head.word.length + 1) :
    (cutStates A source (head.word ++ b :: a :: tail))[cut]? =
      (cutStates A source (head.word ++ a :: b :: tail))[cut]? := by
  rw [← repairCut_eq_cutStates_of_declared head tail declared, repairCut,
    Array.getElem?_setIfInBounds, if_neg (Ne.symm other)]

/-- A flip between two runs has the exact cut-array update at its swap position. -/
theorem Flip.repairs_one_cut {A : Automaton State Event} {source : State}
    {before after : Run A source} (flip : Flip A source before after) :
    ∃ position newFirst,
      repairCut A (cutStates A source before.word) position newFirst =
        cutStates A source after.word := by
  cases flip with
  | swap head a b tail declared left right =>
    exact ⟨head.word.length, b,
      by rw [left, right, repairCut_eq_cutStates_of_declared head tail declared]⟩

namespace StaleCut

inductive Letter where
  | a | b | c

private def step (state : Bool) : Letter → Option Bool
  | .b => some (!state)
  | _ => some state

private def permits : Bool → Letter → Letter → Bool
  | false, .a, .b | false, .b, .a | false, .a, .c | false, .c, .a => true
  | _, _, _ => false

def automaton : Automaton Bool Letter where
  step := step
  declared state first second := permits state first second = true
  symmetric := by
    intro state first second h
    cases state <;> cases first <;> cases second <;> exact h
  irreflexive := by
    intro state letter h
    cases state <;> cases letter <;> cases h
  square := by
    intro state first second h
    cases state <;> cases first <;> cases second <;> simp_all [permits, step]

def abc : Run automaton false := ⟨[.a, .b, .c], true, rfl⟩
def bac : Run automaton false := ⟨[.b, .a, .c], true, rfl⟩

/-- After the valid first flip, the old cut accepts the next exchange of
`a,c`. The repaired cut is the actual base and rejects it. -/
theorem false_acceptance :
    Flip automaton false abc bac ∧
    ((cutStates automaton false abc.word)[1]?.join).map (fun q => permits q .a .c) =
      some true ∧
    (repairCut automaton (cutStates automaton false abc.word) 0 .b)[1]? =
      (cutStates automaton false bac.word)[1]? ∧
    ((cutStates automaton false bac.word)[1]?.join).map (fun q => permits q .a .c) = some false :=
  ⟨.swap (Run.empty automaton false) .a .b [.c] rfl rfl rfl, rfl, rfl, rfl⟩

end StaleCut

end Minerva.Experiments.RunKoszul.EndingCells

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.cutStates_getElem?' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.cutStates_getElem?
/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.repairCut_eq_cutStates_of_declared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.repairCut_eq_cutStates_of_declared
/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.cutStates_stable_off_middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.cutStates_stable_off_middle
/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Flip.repairs_one_cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Flip.repairs_one_cut
/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.StaleCut.false_acceptance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.StaleCut.false_acceptance
