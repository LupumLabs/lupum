import Minerva.Transition.PricedWordSummary

set_option autoImplicit false

namespace Minerva.Transition.PricedWordSummary.Examples

open TypedExitTesting PairedRowSpend PairedRowBudget

private inductive Command
  | choose | drop | final | tick

private def Reply : Command → Type
  | .final => Empty
  | _ => Bool

private def rows : (a : Command) → List (((Σ _ : Reply a, Unit) ⊕ Bool) × Nat)
  | .choose => [(.inl ⟨false, ()⟩, 0), (.inl ⟨true, ()⟩, 7)]
  | .drop => [(.inr true, 0)]
  | .final => [(.inr false, 2)]
  | .tick => [(.inl ⟨false, ()⟩, 1)]

private abbrev model : Interface where
  View := Unit
  State _ := Unit
  Command _ := Command
  Response := Reply
  next _ := ()
  Terminal := Bool
  row _ a o := ∃ k, (o, k) ∈ rows a
  total _ a := by
    cases a with
    | choose => exact ⟨.inl ⟨false, ()⟩, 0, by simp [rows]⟩
    | drop => exact ⟨.inr true, 0, by simp [rows]⟩
    | final => exact ⟨.inr false, 2, by simp [rows]⟩
    | tick => exact ⟨.inl ⟨false, ()⟩, 1, by simp [rows]⟩

private def prices : Pricing model where
  priced _ a o k := (o, k) ∈ rows a
  project _ _ _ := Iff.rfl

private def table : Table prices where
  views := [()]
  states _ := [()]
  commands _ := [.choose, .drop, .final, .tick]
  responses a := match a with
    | .choose | .drop | .tick => [false, true]
    | .final => []
  allViews := by intro v; cases v; simp
  allStates := by intro v s; change s ∈ ([()] : List Unit); cases s; simp
  allCommands := by intro v a; cases a <;> simp
  allResponses := by
    intro v a r
    cases a with
    | choose | drop | tick => cases r <;> simp
    | final => cases r
  rows _ := rows
  exactRow _ _ _ _ := Iff.rfl

private instance : Keys model where
  state _ := by change DecidableEq Unit; infer_instance
  stateHash _ := inferInstanceAs (Hashable Unit)
  terminal := instDecidableEqBool
  terminalHash := inferInstanceAs (Hashable Bool)
  response a := by change DecidableEq (Reply a); cases a <;> (unfold Reply; infer_instance)

private def choose : Word model () () := .edge Command.choose false
private def drop : Word model () () := .edge Command.drop false
private def tick : Word model () () := .edge Command.tick false
private def zero : model.State () → Option Nat := fun _ => some 0

private def chooseDrop : Replay model () () := .word (choose.append drop)
private def dropChoose : Replay model () () := .word (drop.append choose)

-- Both returning products are absent. Their all-row exposure differs.
#guard (chooseDrop.summarize table).returns () () == none
#guard (dropChoose.summarize table).returns () () == none
#guard (choose.summarize table).returns () () == some 0
#guard (chooseDrop.check table zero 0 .within) == false
#guard (dropChoose.check table zero 0 .within) == true

-- An empty selected posterior retains the old reason and the unchosen overflow.
#guard (chooseDrop.check table zero 0 .live) == false
#guard (chooseDrop.check table zero 0 (.seen true)) == true
#guard (chooseDrop.check table zero 0 (.sourceAt Command.final true)) == true
#guard (chooseDrop.check table zero 0 (.sourceAt Command.final false)) == false
#guard (chooseDrop.check table zero 0 (.withinAfter Command.final)) == false

-- The final command has no declared reply, but contributes its actual rows.
#guard ((Replay.word .nil : Replay model () ()).check table zero 0 (.sourceAt Command.final false)) == true
#guard ((Replay.word .nil : Replay model () ()).check table zero 0 (.withinAfter Command.final)) == false
#guard (Probe.query (.withinAfter Command.final : Probe model ())).depth == 1

-- The checker evaluates 2^60 selected commands by composing materialized summaries.
private def long : Replay model () () := .power tick (2 ^ 60)

#guard long.length == 1152921504606846976
#guard (long.summarize table).returns () () == some (2 ^ 60)
#guard (long.check table zero (2 ^ 60) .within) == true
#guard (long.check table (fun _ => some 1) (2 ^ 60) .within) == false
#guard (long.checkSeparation table zero (fun _ => some 1) (2 ^ 60) .within) == true
#guard ((Replay.power tick 0).check table (fun _ => none) 0 .within) == true

private def tracedTable : Table prices :=
  { table with
    rows := fun s a => dbgTrace "unexpected row access" (fun _ => table.rows s a)
    exactRow := fun s a o fee => table.exactRow s a o fee }

/-- info: true -/
#guard_msgs in
#eval (Replay.power tick 0).check tracedTable zero 0 .within

section CompetingPaths

private def crossRows (v s : Bool) : List (((Σ _ : Unit, Bool) ⊕ Bool) × Nat) :=
  match v, s with
  | false, false => [(.inl ⟨(), false⟩, 1), (.inl ⟨(), true⟩, 5), (.inr false, 2)]
  | false, true => [(.inl ⟨(), false⟩, 0)]
  | true, false => [(.inl ⟨(), false⟩, 7), (.inr false, 20)]
  | true, true => [(.inl ⟨(), false⟩, 8), (.inl ⟨(), true⟩, 0), (.inr false, 1), (.inr true, 1)]

private abbrev cross : Interface where
  View := Bool
  State _ := Bool
  Command _ := Unit
  Response _ := Unit
  next {v} {_} _ := !v
  Terminal := Bool
  row {v} s _ o := ∃ k, (o, k) ∈ crossRows v s
  total {v} s _ := by
    cases v <;> cases s
    · exact ⟨.inl ⟨(), false⟩, 1, by simp [crossRows]⟩
    · exact ⟨.inl ⟨(), false⟩, 0, by simp [crossRows]⟩
    · exact ⟨.inl ⟨(), false⟩, 7, by simp [crossRows]⟩
    · exact ⟨.inl ⟨(), false⟩, 8, by simp [crossRows]⟩

private def crossPricing : Pricing cross where
  priced {v} s _ o k := (o, k) ∈ crossRows v s
  project _ _ _ := Iff.rfl

private def crossTable : Table crossPricing where
  views := [false, true]
  states v := if v then [true, false] else [false, true]
  commands _ := [()]
  responses _ := [()]
  allViews v := by cases v <;> simp
  allStates {v} s := by
    change s ∈ (if v then [true, false] else [false, true])
    cases v <;> cases s <;> simp
  allCommands a := by cases a; simp
  allResponses r := by cases r; simp
  rows {v} s _ := crossRows v s
  exactRow _ _ _ _ := Iff.rfl

private instance : Keys cross where
  state _ := by change DecidableEq Bool; infer_instance
  stateHash _ := inferInstanceAs (Hashable Bool)
  terminal := instDecidableEqBool
  terminalHash := inferInstanceAs (Hashable Bool)
  response _ := by change DecidableEq Unit; infer_instance

private def lap : Word cross false false :=
  (Word.edge (I := cross) (v := false) () ()).append (.edge () ())

private def lapReplay : Replay cross false false := .power lap 2
private def startFalse : cross.State false → Option Nat := fun s => if s then none else some 0

-- The two intermediate states compete for one endpoint. Its largest exposure
-- comes from the other path, whose terminal row cannot contribute a return.
#guard (lap.summarize crossTable).returns false false == some 13
#guard (lap.summarize crossTable).returns false true == some 5
#guard (lap.summarize crossTable).returns true true == none
#guard (lap.summarize crossTable).exposed false == some 21
-- The prior reason and both reached rows share false. Only the second row adds true.
#guard ((lap.summarize crossTable).reasons false).length == 2
#guard ((lap.summarize crossTable).reasons false).contains true
#guard (lapReplay.summarize crossTable).returns false false == some 26
#guard lapReplay.check crossTable startFalse 33 .within == false
#guard lapReplay.check crossTable startFalse 34 .within == true
#guard lapReplay.check crossTable startFalse 34 (.seen false) == true

end CompetingPaths

section SparseReplay

private abbrev sparseSize : Nat := 1024

private def sparseRows (s : Fin sparseSize) :
    List (((Σ _ : Bool, Fin sparseSize) ⊕ Bool) × Nat) :=
  (.inl ⟨false, s + 1⟩, 0) ::
    if s = 5 then [(.inl ⟨true, s⟩, 100), (.inr false, 100)]
    else [(.inl ⟨true, s⟩, 4), (.inr true, 3)]

private abbrev sparse : Interface where
  View := Unit
  State _ := Fin sparseSize
  Command _ := Unit
  Response _ := Bool
  next _ := ()
  Terminal := Bool
  row s _ o := ∃ k, (o, k) ∈ sparseRows s
  total s _ := ⟨.inl ⟨false, s + 1⟩, 0, List.mem_cons_self⟩

private def sparsePricing : Pricing sparse where
  priced s _ o k := (o, k) ∈ sparseRows s
  project _ _ _ := Iff.rfl

private def sparseTable : Table sparsePricing where
  views := [()]
  states _ := List.finRange sparseSize
  commands _ := [()]
  responses _ := [false, true]
  allViews := by intro v; cases v; exact List.mem_cons_self
  allStates s := List.mem_finRange s
  allCommands := by intro v a; cases a; exact List.mem_cons_self
  allResponses := by
    intro v a r
    cases r
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  rows s _ := sparseRows s
  exactRow _ _ _ _ := Iff.rfl

private instance : Keys sparse where
  state _ := inferInstanceAs (DecidableEq (Fin sparseSize))
  stateHash _ := inferInstanceAs (Hashable (Fin sparseSize))
  response _ := inferInstanceAs (DecidableEq Bool)
  terminal := inferInstanceAs (DecidableEq Bool)
  terminalHash := inferInstanceAs (Hashable Bool)

private def sparseStep : Word sparse () () := .edge () false

private def sparseLap : Summary sparse () () :=
  (sparseStep.append sparseStep).summarize sparseTable

private def sparseStart (s : sparse.State ()) : Option Nat :=
  if s = 0 then some 0 else none

private def sparseArrival : sparse.State () → Option Nat :=
  sparseLap.advance sparseTable sparseStart

-- One attained return per source survives composition and a present zero
-- reaches one endpoint. A different state's costly rows stay unreachable.
#guard sparseLap.cells.size == sparseSize
#guard sparseLap.cells.toList.all (fun (_, row) => row.returns.size == 1)
#guard sparseLap.returns 0 2 == some 0 && sparseLap.returns 0 0 == none
#guard sparseArrival 2 == some 0 && sparseArrival 0 == none

private def sparseReplay : Replay sparse () () := .power sparseStep 2

#guard sparseReplay.check sparseTable sparseStart 4 .within
#guard !(sparseReplay.check sparseTable sparseStart 3 .within)
#guard sparseReplay.check sparseTable sparseStart 4 (.seen true)
#guard !(sparseReplay.check sparseTable sparseStart 4 (.seen false))

private def leftToOne : Summary sparse () () :=
  ⟨(∅ : Std.HashMap _ _).insert 0 ⟨(∅ : Std.HashMap _ _).insert 1 0, some 0, []⟩⟩

private def rightWithDenseUnused : Summary sparse () () :=
  let states := List.finRange sparseSize
  let dense := states.foldl (fun row t => row.insert t 100) (∅ : Std.HashMap _ _)
  ⟨states.foldl (fun rows s => rows.insert s
    (if s = 1 then ⟨(∅ : Std.HashMap _ _).insert 2 0, some 4, [true]⟩
     else ⟨dense, some 100, [false]⟩)) ∅⟩

-- The left selects one sparse successor. All other right rows are dense.
#guard
  let composed := leftToOne.comp sparseTable rightWithDenseUnused
  composed.returns 0 2 == some 0 && composed.returns 0 0 == none &&
    composed.returns 1 2 == none && composed.exposed 0 == some 4 &&
    composed.reasons 0 == [true]

end SparseReplay

end Minerva.Transition.PricedWordSummary.Examples
