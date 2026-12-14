import DependentPayload.Occurrence.Funs
import Mathlib.Data.List.Basic

/-! Source-derived equations for the bounded selected-head execution profile.
The tag lists specify the address interface; all execution theorems unfold the
actual generated Rust definitions. Charges concern successful structural work. -/

namespace Minerva.Verification.DependentPayload.OccurrenceKernel

open Aeneas Aeneas.Std Result WP
open dependent_occurrence

def opposite : Direction → Direction
  | .Forward => .Backward
  | .Backward => .Forward

def tags (direction : Direction) (branch : Branch) (index : Usize) : alloc.vec.Vec Tag :=
  ⟨match direction, branch with
    | .Forward, .A => [.Left, .Left, .Capture index, .Stop]
    | .Forward, .B => [.Left, .Right, .Capture index, .Stop]
    | .Forward, .C => [.Right, .Capture index, .Stop]
    | .Backward, .A => [.Left, .Capture index, .Stop]
    | .Backward, .B => [.Right, .Left, .Capture index, .Stop]
    | .Backward, .C => [.Right, .Right, .Capture index, .Stop],
    by cases direction <;> cases branch <;> simp <;> scalar_tac⟩

def initialAddress (scope : Usize) : Address :=
  ⟨scope, 0#usize, ⟨[.Stop], by simp; scalar_tac⟩⟩

def headAddress (scope : Usize) (direction : Direction) (branch : Branch) (index : Usize) : Address :=
  ⟨scope, 1#usize, tags direction branch index⟩

def rows {P : Type} (source : Source P) : Branch → alloc.vec.Vec (Row P)
  | .A => source.a
  | .B => source.b
  | .C => source.c

def charge : Branch → Usize
  | .B => 9#usize
  | .A | .C => 8#usize

private theorem vec_index {A : Type} (v : alloc.vec.Vec A) (i : Usize)
    (bounded : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice A) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨_, result, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i bounded)
  exact result

theorem parse_tags (direction : Direction) (branch : Branch) (index : Usize) :
    dependent_occurrence.parse direction (tags direction branch index) = ok (.Ok (branch, index)) := by
  cases direction <;> cases branch <;>
    simp [dependent_occurrence.parse, tags, alloc.vec.Vec.index_usize]

set_option maxHeartbeats 2000000 in
theorem parse_sound (direction : Direction) (raw : alloc.vec.Vec Tag) (choice : Branch) (offset : Usize)
    (returned : dependent_occurrence.parse direction raw = ok (.Ok (choice, offset))) :
    raw = tags direction choice offset := by
  by_cases three : raw.len = 3#usize
  · have length : raw.val.length = 3 := by simpa using congrArg UScalar.val three
    obtain ⟨x, y, z, shape⟩ := List.length_eq_three.mp length
    rcases raw with ⟨items, bounded⟩
    dsimp at shape
    subst items
    cases direction <;> cases x <;> cases y <;> cases z <;>
      simp_all [dependent_occurrence.parse, alloc.vec.Vec.index_usize, tags]
    all_goals rcases returned with ⟨rfl, rfl⟩; rfl
  · by_cases four : raw.len = 4#usize
    · have length : raw.val.length = 4 := by simpa using congrArg UScalar.val four
      obtain ⟨x, y, z, w, shape⟩ := List.length_eq_four.mp length
      rcases raw with ⟨items, bounded⟩
      dsimp at shape
      subst items
      cases direction <;> cases x <;> cases y <;> cases z <;> cases w <;>
        simp_all [dependent_occurrence.parse, alloc.vec.Vec.index_usize, tags]
      all_goals rcases returned with ⟨rfl, rfl⟩; rfl
    · simp [dependent_occurrence.parse, three, four] at returned

set_option maxHeartbeats 2000000 in
theorem parse_total (direction : Direction) (raw : alloc.vec.Vec Tag) :
    ∃ result, dependent_occurrence.parse direction raw = ok result := by
  by_cases three : raw.len = 3#usize
  · have length : raw.val.length = 3 := by simpa using congrArg UScalar.val three
    obtain ⟨x, y, z, shape⟩ := List.length_eq_three.mp length
    rcases raw with ⟨items, bounded⟩
    dsimp at shape
    subst items
    cases direction <;> cases x <;> cases y <;> cases z <;>
      simp [dependent_occurrence.parse, alloc.vec.Vec.index_usize, Usize.ofNatCore]
  · by_cases four : raw.len = 4#usize
    · have length : raw.val.length = 4 := by simpa using congrArg UScalar.val four
      obtain ⟨x, y, z, w, shape⟩ := List.length_eq_four.mp length
      rcases raw with ⟨items, bounded⟩
      dsimp at shape
      subst items
      cases direction <;> cases x <;> cases y <;> cases z <;> cases w <;>
        simp [dependent_occurrence.parse, alloc.vec.Vec.index_usize, Usize.ofNatCore]
    · exact ⟨.Err .Path, by simp [dependent_occurrence.parse, three, four]⟩

theorem parse_success_iff (direction : Direction) (raw : alloc.vec.Vec Tag) (choice : Branch) (offset : Usize) :
    dependent_occurrence.parse direction raw = ok (.Ok (choice, offset)) ↔ raw = tags direction choice offset :=
  ⟨parse_sound direction raw choice offset, fun same => same ▸ parse_tags direction choice offset⟩

theorem encode_tags (direction : Direction) (branch : Branch) (index : Usize) :
    dependent_occurrence.encode direction branch index = ok (tags (opposite direction) branch index) := by
  cases direction <;> cases branch <;>
    simp [dependent_occurrence.encode, tags, opposite, alloc.vec.Vec.push, alloc.vec.Vec.new,
      U32.max, U32.numBits]

theorem row_lookup {P : Type} (source : Source P) (branch : Branch) (index : Usize) :
    dependent_occurrence.row source branch index = ok ((rows source branch).val[index.val]?) := by
  cases branch <;>
    simp [dependent_occurrence.row, rows, alloc.vec.Vec.deref, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq]

theorem execute_head {P : Type} (source : Source P) (direction : Direction) (branch : Branch)
    (index remaining : Usize) (selected : Row P)
    (lookup : (rows source branch).val[index.val]? = some selected)
    (funded : (charge branch).val ≤ remaining.val) :
    ∃ rest, dependent_occurrence.execute source direction
        (headAddress source.scope direction branch index) remaining =
      ok (.Ok ⟨headAddress source.scope (opposite direction) branch index,
        selected.prefix, selected.release,
        ⟨(tags direction branch index).len, (tags (opposite direction) branch index).len, 1#usize⟩,
        rest⟩) ∧ rest.val + (charge branch).val = remaining.val := by
  obtain ⟨rest, sub, value⟩ := spec_imp_exists
    (Usize.sub_spec (x := remaining) (y := charge branch) (by scalar_tac))
  refine ⟨rest, ?_, by have := value.1; omega⟩
  have parsed := parse_tags direction branch index
  have encoded := encode_tags direction branch index
  have selectedRow : dependent_occurrence.row source branch index = ok (some selected) := by
    rw [row_lookup, lookup]
  cases direction <;> cases branch <;>
    simp_all [dependent_occurrence.execute, headAddress,
      core.result.Result.Insts.CoreOpsTry.branch, charge, tags, opposite, alloc.vec.Vec.len,
      Usize.ofNatCore]

theorem execute_initial {P : Type} (source : Source P) (direction : Direction) (remaining : Usize)
    (funded : 2 ≤ remaining.val) :
    ∃ rest, dependent_occurrence.execute source direction (initialAddress source.scope) remaining =
      ok (.Ok ⟨initialAddress source.scope, source.initial, 0#usize,
        ⟨1#usize, 1#usize, 0#usize⟩, rest⟩) ∧ rest.val + 2 = remaining.val := by
  obtain ⟨rest, sub, value⟩ := spec_imp_exists
    (Usize.sub_spec (x := remaining) (y := 2#usize) (by scalar_tac))
  refine ⟨rest, ?_, ?_⟩
  · simp [dependent_occurrence.execute, initialAddress, alloc.vec.Vec.index_usize, sub,
      show ¬ remaining < 2#usize by scalar_tac]
  · have h : rest.val = remaining.val - 2 := by simpa using value.1
    omega

theorem charge_tags (direction : Direction) (branch : Branch) (index : Usize) :
    (tags direction branch index).len.val + (tags (opposite direction) branch index).len.val + 1 =
      (charge branch).val := by
  cases direction <;> cases branch <;> rfl

theorem execute_head_roundtrip {P : Type} (source : Source P) (direction : Direction) (branch : Branch)
    (index remaining : Usize) (selected : Row P)
    (lookup : (rows source branch).val[index.val]? = some selected)
    (funded : 2 * (charge branch).val ≤ remaining.val) :
    ∃ first second : Selected P,
      dependent_occurrence.execute source direction (headAddress source.scope direction branch index) remaining =
        ok (.Ok first) ∧
      dependent_occurrence.execute source (opposite direction) first.address first.remaining = ok (.Ok second) ∧
      second.address = headAddress source.scope direction branch index ∧
      first.prefix = selected.prefix ∧ second.prefix = selected.prefix ∧
      second.remaining.val + 2 * (charge branch).val = remaining.val := by
  obtain ⟨middle, first, first_charge⟩ := execute_head source direction branch index remaining selected lookup (by omega)
  obtain ⟨after, second, second_charge⟩ := execute_head source (opposite direction) branch index middle selected lookup (by omega)
  refine ⟨_, _, first, second, ?_, rfl, rfl, ?_⟩
  · cases direction <;> rfl
  · change after.val + 2 * (charge branch).val = remaining.val
    omega

theorem execute_head_resource {P : Type} (source : Source P) (direction : Direction) (branch : Branch)
    (index remaining : Usize) (short : remaining.val < (charge branch).val) :
    dependent_occurrence.execute source direction (headAddress source.scope direction branch index) remaining =
      ok (.Err (.Resource (charge branch))) := by
  have parsed := parse_tags direction branch index
  cases direction <;> cases branch <;>
    simp_all [dependent_occurrence.execute, headAddress, charge, tags,
      core.result.Result.Insts.CoreOpsTry.branch]

theorem execute_head_capture {P : Type} (source : Source P) (direction : Direction) (branch : Branch)
    (index remaining : Usize) (absent : (rows source branch).val[index.val]? = none)
    (funded : (charge branch).val ≤ remaining.val) :
    dependent_occurrence.execute source direction (headAddress source.scope direction branch index) remaining =
      ok (.Err .Capture) := by
  have parsed := parse_tags direction branch index
  have missing : dependent_occurrence.row source branch index = ok none := by rw [row_lookup, absent]
  cases direction <;> cases branch <;>
    simp_all [dependent_occurrence.execute, headAddress, charge, tags,
      core.result.Result.Insts.CoreOpsTry.branch]

theorem execute_unsupported {P : Type} (source : Source P) (direction : Direction) (address : Address)
    (remaining : Usize) (scope : address.scope = source.scope) (later : 1 < address.cut.val) :
    dependent_occurrence.execute source direction address remaining = ok (.Err .UnsupportedCut) := by
  simp [dependent_occurrence.execute, scope, show address.cut > 1#usize by scalar_tac]

/-- Complete successful profile: exact canonical input/output paths, original
whole record, release, selected access, and successful structural charge. -/
def Successful {P : Type} (source : Source P) (direction : Direction) (address : Address)
    (remaining : Usize) (output : Selected P) : Prop :=
  (address = initialAddress source.scope ∧ output.address = initialAddress source.scope ∧
    output.prefix = source.initial ∧ output.release = 0#usize ∧
    output.work = ⟨1#usize, 1#usize, 0#usize⟩ ∧ output.remaining.val + 2 = remaining.val) ∨
  ∃ choice offset selected,
    address = headAddress source.scope direction choice offset ∧
    (rows source choice).val[offset.val]? = some selected ∧
    output.address = headAddress source.scope (opposite direction) choice offset ∧
    output.prefix = selected.prefix ∧ output.release = selected.release ∧
    output.work = ⟨(tags direction choice offset).len, (tags (opposite direction) choice offset).len, 1#usize⟩ ∧
    output.remaining.val + (charge choice).val = remaining.val

/-- Every raw input has a normal modeled result. Accepted paths are exactly
within the concrete canonical profile; malformed inputs cannot panic here. -/
theorem execute_checked {P : Type} (source : Source P) (direction : Direction) (address : Address)
    (remaining : Usize) :
    ∃ result, dependent_occurrence.execute source direction address remaining = ok result ∧
      ∀ output, result = .Ok output → Successful source direction address remaining output := by
  rcases address with ⟨scope, cut, raw⟩
  by_cases namespace_matches : scope = source.scope
  · subst scope
    by_cases later : 1 < cut.val
    · exact ⟨.Err .UnsupportedCut, execute_unsupported source direction _ remaining rfl later,
        by intro output impossible; cases impossible⟩
    · by_cases zero : cut = 0#usize
      · subst cut
        by_cases one : raw.len = 1#usize
        · have length : raw.val.length = 1 := by simpa using congrArg UScalar.val one
          obtain ⟨tag, shape⟩ := List.length_eq_one_iff.mp length
          rcases raw with ⟨items, bounded⟩
          dsimp at shape
          subst items
          cases tag with
          | Left | Right | Capture _ =>
            exact ⟨.Err .Path, by simp [dependent_occurrence.execute, alloc.vec.Vec.index_usize],
              by intro output impossible; cases impossible⟩
          | Stop =>
            by_cases funded : 2 ≤ remaining.val
            · obtain ⟨rest, run, allowance⟩ := execute_initial source direction remaining funded
              refine ⟨_, run, ?_⟩
              intro output same
              cases same
              exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, allowance⟩
            · exact ⟨.Err (.Resource 2#usize),
                by simp [dependent_occurrence.execute, alloc.vec.Vec.index_usize,
                  show remaining < 2#usize by scalar_tac],
                by intro output impossible; cases impossible⟩
        · exact ⟨.Err .Path, by simp [dependent_occurrence.execute, one],
            by intro output impossible; cases impossible⟩
      · have one : cut = 1#usize := by apply UScalar.eq_of_val_eq; scalar_tac
        subst cut
        obtain ⟨parsed, parsed_run⟩ := parse_total direction raw
        cases parsed with
        | Err error =>
          exact ⟨.Err error,
            by simp [dependent_occurrence.execute, parsed_run,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual],
            by intro output impossible; cases impossible⟩
        | Ok pair =>
          rcases pair with ⟨choice, offset⟩
          have canonical := parse_sound direction raw choice offset parsed_run
          subst raw
          by_cases funded : (charge choice).val ≤ remaining.val
          · cases lookup : (rows source choice).val[offset.val]? with
            | none => exact ⟨.Err .Capture, execute_head_capture source direction choice offset remaining lookup funded,
                by intro output impossible; cases impossible⟩
            | some selected =>
              obtain ⟨rest, run, allowance⟩ := execute_head source direction choice offset remaining selected lookup funded
              refine ⟨_, run, ?_⟩
              intro output same
              cases same
              exact Or.inr ⟨choice, offset, selected, rfl, lookup, rfl, rfl, rfl, rfl, allowance⟩
          · exact ⟨.Err (.Resource (charge choice)),
              execute_head_resource source direction choice offset remaining (by omega),
              by intro output impossible; cases impossible⟩
  · exact ⟨.Err .Scope, by simp [dependent_occurrence.execute, namespace_matches],
      by intro output impossible; cases impossible⟩

theorem execute_success_shape {P : Type} (source : Source P) (direction : Direction) (address : Address)
    (remaining : Usize) (output : Selected P)
    (returned : dependent_occurrence.execute source direction address remaining = ok (.Ok output)) :
    Successful source direction address remaining output := by
  obtain ⟨result, run, checked⟩ := execute_checked source direction address remaining
  exact checked output (Result.ok.inj (run.symm.trans returned))

end Minerva.Verification.DependentPayload.OccurrenceKernel

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.opposite' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.opposite

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.tags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.tags

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.initialAddress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.initialAddress

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.headAddress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.headAddress

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.rows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.rows

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.charge

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.parse_tags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.parse_tags

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.parse_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.parse_sound

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.parse_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.parse_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.parse_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.parse_success_iff

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.encode_tags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.encode_tags

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.row_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.row_lookup

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.execute_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.execute_head

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.execute_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.execute_initial

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.charge_tags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.charge_tags

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.execute_head_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.execute_head_roundtrip

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.execute_head_resource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.execute_head_resource

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.execute_head_capture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.execute_head_capture

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.execute_unsupported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.execute_unsupported

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.Successful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.Successful

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.execute_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.execute_checked

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceKernel.execute_success_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceKernel.execute_success_shape
