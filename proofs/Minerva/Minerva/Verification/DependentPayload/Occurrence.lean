import Minerva.Verification.DependentPayload.OccurrenceKernel
import Minerva.Affect.DependentCode.SelectedHeadExecution

/-! The actual generated selected-head kernel realizes the existing supplied
all-cut transport at cuts zero and one. A representation fixes the exact source
and whole records; equality of numeric namespace labels is not source identity. -/

namespace Minerva.Verification.DependentPayload.Occurrence

open Aeneas Aeneas.Std Result
open dependent_occurrence OccurrenceKernel
open Minerva.Affect.DependentCode Nested SelectedHead

set_option backward.isDefEq.respectTransparency false

abbrev Snapshot := (ctx : Context) × LawfulPackets ctx

def cutSnapshot {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth : Nat) (token : (supplied.take depth).Token) : Snapshot :=
  ⟨(code.prefix depth).finalContext ctx, (supplied.take depth).final token⟩

def branch {a b c : Rows} : Coordinate a b c → Branch
  | .a _ => .A
  | .b _ => .B
  | .c _ => .C

def index {a b c : Rows} : Coordinate a b c → Nat
  | .a i | .b i | .c i => i.val

def schema (a b c : Rows) : Branch → Rows
  | .A => a
  | .B => b
  | .C => c

def coordinateAt (a b c : Rows) (choice : Branch) (offset : Usize) : Option (Coordinate a b c) :=
  match choice with
  | .A => if bound : offset.val < a.length then some (.a ⟨offset.val, bound⟩) else none
  | .B => if bound : offset.val < b.length then some (.b ⟨offset.val, bound⟩) else none
  | .C => if bound : offset.val < c.length then some (.c ⟨offset.val, bound⟩) else none

theorem index_bound {a b c : Rows} (coordinate : Coordinate a b c) :
    index coordinate < (schema a b c (branch coordinate)).length := by
  cases coordinate <;> exact Fin.isLt _

section Supplied

variable {ctx : Context} {family : Family} {origin : Expr}
  {code : Scheduled.Code} {continuation : Nested.Code}
  {annotation : Has ctx origin (.read family.domain)}
  {prescribed : Scheduled.Formed ctx family origin code}
  {body : Nested.Formed (ctx ++ [⟨family, origin⟩]) continuation}
  {snapshot : LawfulPackets ctx}
  (supplied : Supplied (.call annotation prescribed body) snapshot)
  {a b c : Rows}

def site (shape : supplied.source.raw = SelectedHead.left a b c)
    (coordinate : Coordinate a b c) : Scheduled.Site supplied.source.raw :=
  cast (congrArg Scheduled.Site shape.symm) (leftSite coordinate)

/-- Whole-record interpretation is separate from native ownership adequacy.
The row relation fixes every original capture, including equal-valued rows. -/
structure Represents {P : Type} (source : Source P) (observe : P → Snapshot) where
  shape : supplied.source.raw = SelectedHead.left a b c
  lengths : ∀ choice, (rows source choice).val.length = (schema a b c choice).length
  initial : observe source.initial = cutSnapshot supplied 0 (zeroToken supplied)
  record : ∀ coordinate : Coordinate a b c,
    let selected := (rows source (branch coordinate)).val[index coordinate]'(by
      rw [lengths]; exact index_bound coordinate)
    observe selected.prefix = cutSnapshot supplied 1 (headToken supplied (site supplied shape coordinate)) ∧
      selected.release.val = (site supplied shape coordinate).release

namespace Represents

variable {supplied} {P : Type} {source : Source P} {observe : P → Snapshot}
  (represented : Represents (a := a) (b := b) (c := c) supplied source observe)

def scalarIndex (coordinate : Coordinate a b c) : Usize :=
  Usize.ofNatCore (index coordinate) (by
    have bounded := index_bound coordinate
    rw [← represented.lengths] at bounded
    have maximum := (rows source (branch coordinate)).property
    scalar_tac)

def selected (coordinate : Coordinate a b c) : Row P :=
  (rows source (branch coordinate)).val[index coordinate]'(by
    rw [represented.lengths]; exact index_bound coordinate)

theorem lookup (coordinate : Coordinate a b c) :
    (rows source (branch coordinate)).val[(represented.scalarIndex coordinate).val]? =
      some (represented.selected coordinate) := by
  simp [scalarIndex, selected]

/-- Decode the flat header and the actual generated constructor trie, then
check its captured index against this exact semantic source schema. -/
def decode (_represented : Represents (a := a) (b := b) (c := c) supplied source observe)
    (direction : Direction) (address : Address) : Option (Coordinate a b c) :=
  if address.scope = source.scope ∧ address.cut = 1#usize then
    match dependent_occurrence.parse direction address.tags with
    | .ok (.Ok (choice, offset)) => coordinateAt a b c choice offset
    | _ => none
  else none

theorem decode_head (direction : Direction) (coordinate : Coordinate a b c) :
    represented.decode direction
      (headAddress source.scope direction (branch coordinate) (represented.scalarIndex coordinate)) =
        some coordinate := by
  unfold decode
  simp only [headAddress, and_self, ite_true, parse_tags]
  cases coordinate <;> simp [branch, coordinateAt, scalarIndex, index]

def decodeSource (address : Address) : Option (supplied.take 1).Token :=
  (represented.decode .Forward address).map
    (fun coordinate => headToken supplied (site supplied represented.shape coordinate))

def decodeTarget (address : Address) : Option (supplied.reassociateHead.take 1).Token :=
  (represented.decode .Backward address).map
    (fun coordinate => headToken supplied.reassociateHead
      (supplied.source.raw.reassociateSites (site supplied represented.shape coordinate)))

/-- The generated forward call returns the original whole record and the
coordinate of the supplied associator's actual cut map. No full token is used. -/
theorem forward (coordinate : Coordinate a b c) (remaining : Usize)
    (funded : (charge (branch coordinate)).val ≤ remaining.val) :
    ∃ output : Selected P,
      dependent_occurrence.execute source .Forward
        (headAddress source.scope .Forward (branch coordinate) (represented.scalarIndex coordinate)) remaining =
          ok (.Ok output) ∧
      output.address = headAddress source.scope .Backward (branch coordinate) (represented.scalarIndex coordinate) ∧
      represented.decode .Backward output.address = some coordinate ∧
      represented.decodeTarget output.address = some
        (supplied.reassociateHeadTransport.cutEquiv 1
          (headToken supplied (site supplied represented.shape coordinate))) ∧
      output.prefix = (represented.selected coordinate).prefix ∧
      observe output.prefix = cutSnapshot supplied.reassociateHead 1
        (supplied.reassociateHeadTransport.cutEquiv 1
          (headToken supplied (site supplied represented.shape coordinate))) ∧
      output.release.val = (supplied.reassociateHead.take 1).release
        (supplied.reassociateHeadTransport.cutEquiv 1
          (headToken supplied (site supplied represented.shape coordinate))) ∧
      output.work.row_reads = 1#usize ∧
      output.remaining.val + (charge (branch coordinate)).val = remaining.val := by
  obtain ⟨rest, run, allowance⟩ := execute_head source .Forward (branch coordinate)
    (represented.scalarIndex coordinate) remaining (represented.selected coordinate) (represented.lookup coordinate) funded
  refine ⟨_, run, rfl, represented.decode_head .Backward coordinate, ?_, rfl, ?_, ?_, rfl, allowance⟩
  · simp only [decodeTarget, opposite, represented.decode_head, Option.map_some]
    exact congrArg some (headToken_transport supplied _).symm
  · exact (represented.record coordinate).1.trans
      (congrArg (Sigma.mk _) (supplied.reassociateHeadTransport.cut_final 1 _)).symm
  · rw [supplied.reassociateHeadTransport.cut_release, headToken_release]
    exact (represented.record coordinate).2

/-- The inverse selects the original source row; it does not invert a payload
projection or infer a lost record from an equal packet. -/
theorem backward (coordinate : Coordinate a b c) (remaining : Usize)
    (funded : (charge (branch coordinate)).val ≤ remaining.val) :
    ∃ output : Selected P,
      dependent_occurrence.execute source .Backward
        (headAddress source.scope .Backward (branch coordinate) (represented.scalarIndex coordinate)) remaining =
          ok (.Ok output) ∧
      output.address = headAddress source.scope .Forward (branch coordinate) (represented.scalarIndex coordinate) ∧
      represented.decode .Forward output.address = some coordinate ∧
      represented.decodeSource output.address = some
        ((supplied.reassociateHeadTransport.cutEquiv 1).symm
          (headToken supplied.reassociateHead
            (supplied.source.raw.reassociateSites (site supplied represented.shape coordinate)))) ∧
      output.prefix = (represented.selected coordinate).prefix ∧
      observe output.prefix = cutSnapshot supplied 1
        ((supplied.reassociateHeadTransport.cutEquiv 1).symm
          (headToken supplied.reassociateHead
            (supplied.source.raw.reassociateSites (site supplied represented.shape coordinate)))) ∧
      output.remaining.val + (charge (branch coordinate)).val = remaining.val := by
  obtain ⟨rest, run, allowance⟩ := execute_head source .Backward (branch coordinate)
    (represented.scalarIndex coordinate) remaining (represented.selected coordinate) (represented.lookup coordinate) funded
  refine ⟨_, run, rfl, represented.decode_head .Forward coordinate, ?_, rfl, ?_, allowance⟩
  · simp only [decodeSource, opposite, represented.decode_head, Option.map_some]
    rw [← headToken_transport, Equiv.symm_apply_apply]
  · rw [← headToken_transport, Equiv.symm_apply_apply]
    exact (represented.record coordinate).1

include represented in
theorem initial_execution (direction : Direction) (remaining : Usize) (funded : 2 ≤ remaining.val) :
    ∃ output : Selected P,
      dependent_occurrence.execute source direction (initialAddress source.scope) remaining = ok (.Ok output) ∧
      output.prefix = source.initial ∧
      observe output.prefix = cutSnapshot supplied.reassociateHead 0
        (supplied.reassociateHeadTransport.cutEquiv 0 (zeroToken supplied)) ∧
      output.work.row_reads = 0#usize ∧ output.remaining.val + 2 = remaining.val := by
  obtain ⟨rest, run, allowance⟩ := execute_initial source direction remaining funded
  refine ⟨_, run, rfl, ?_, rfl, allowance⟩
  exact (Represents.initial represented).trans
    (congrArg (Sigma.mk _) (supplied.reassociateHeadTransport.cut_final 0 _)).symm

end Represents
end Supplied
end Minerva.Verification.DependentPayload.Occurrence

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Snapshot

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.cutSnapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.cutSnapshot

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.branch' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.branch

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.index' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.index

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.schema' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.schema

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.coordinateAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.coordinateAt

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.index_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.index_bound

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.site

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents.scalarIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents.scalarIndex

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents.selected

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents.lookup

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents.decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents.decode

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents.decode_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents.decode_head

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents.decodeSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents.decodeSource

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents.decodeTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents.decodeTarget

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents.forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents.forward

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents.backward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents.backward

/-- info: 'Minerva.Verification.DependentPayload.Occurrence.Represents.initial_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Occurrence.Represents.initial_execution
