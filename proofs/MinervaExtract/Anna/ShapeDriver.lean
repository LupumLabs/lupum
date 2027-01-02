import Anna.Admission
import Anna.ShapeConstruction
import Anna.ShapeRecognition
import Anna.ScalarReads
import Anna.HexReads
import Anna.ListReads
import Anna.RecordReads

/-! One projection of the recursive dispatcher. The successful
    constructor history rules out running out of recursive calls. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.kind anna.prefix Anna.Paths Anna.Spellings Anna.ShapeConstruction
open Anna.Integers (Input Reply)
open Anna.ShapeReads (Reads)

namespace Anna.ShapeDriver

variable {S F : Type}

def dispatch (src : Source S F) (after : S → Input → Result Reply)
    (k : Kind S F) (input : Input) : Result Reply :=
  anna.read.dispatch (BuiltinFn _ _) (BuiltinFn _ _) (BuiltinFn _ _) (BuiltinFn _ _) k input
    (fun key : Str => anna.spelling.named key input)
    (fun f => ok (src.required f, src.key f))
    (fun p => after (src.field p.1) p.2)
    (fun p => after p.1 p.2)

def after (src : Source S F) : Nat → S → Input → Result Reply
  | 0 => fun _ _ => fail .maximumSizeExceeded
  | n + 1 => fun s => dispatch src (after src n) (src.kind s)

variable {src : Source S F} {c : Cache S} {s : S}

theorem after_exact (made : Made src c s) (fuel : Nat)
    (room : (c.cost s).wrappers.val < fuel) (input : Input) :
    ∃ r, after src fuel s input = ok r ∧ Reads (src.writes s) input.val r := by
  induction made generalizing fuel input with
  | @node s k o shape spec keys budget stored fold size each ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have node := Made.node shape spec keys budget stored fold size each
      have ready := built node
      have here := (kind node).trans shape
      have agree : ShapeReads.Agrees (Values src k) input.val := by
        rw [← spec]
        exact ShapeReads.agreement (limits src c) ready _
      have child (v : S) (mem : Child src k v) (input : Input) :
          ∃ r, after src n v input = ok r ∧ Reads (src.writes v) input.val r := by
        have level := (checked node).budget
        rw [shape] at level
        have smaller := (level.below v mem).2
        exact ih v mem n (by omega) input
      simp only [after, shape]
      cases k with
      | Text m => rw [spec]; exact ScalarReads.text_exact m input agree
      | Hex m => rw [spec]; exact HexReads.hex_exact m input
      | Bool => rw [spec]; exact ScalarReads.bool_exact input agree
      | Count =>
        obtain ⟨r, run, good⟩ := Integers.count_exact input
        rw [spec]
        exact ⟨r, run, ShapeReads.integer good⟩
      | Int =>
        obtain ⟨r, run, good⟩ := Integers.int_exact input
        rw [spec]
        exact ⟨r, run, ShapeReads.integer good⟩
      | Name keys => exact Keys.names_exact (limits src c) ready here input
      | List m v =>
        rw [spec]
        exact ListReads.list_exact (limits src c) (built (each v rfl))
          (after src n v) (child v rfl) m input
      | Record fs =>
        have unique := (checked node).distinct
        rw [shape] at unique
        rw [spec, ← values src c (.Record fs)]
        exact RecordReads.record_exact (limits src c) ready here unique
          (fun p => after src n (src.field p.1) p.2)
          (fun f mem => child _ ⟨f, mem, rfl⟩) input
      | Nullable v =>
        rw [spec]
        exact ScalarReads.nullable_exact input (after src n v) agree (child v rfl input)
      | AnyOf vs =>
        exact UnionReads.any_of (limits src c) ready here input.val
          (fun v => after src n v input) (fun v mem => child v mem input)

/-- info: 'Anna.ShapeDriver.after_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms after_exact

def recognize (src : Source S F) (s : S) (input : Input) : Result Prefix :=
  ShapeRecognition.recognize input (after src 256 s)

theorem recognize_exact (made : Made src c s) (input : Input) :
    ∃ p, recognize src s input = ok p ∧ ShapeRecognition.Exact (src.writes s) input.val p :=
  ShapeRecognition.recognize_exact (limits src c) (built made) input (after src 256 s)
    (after_exact made 256 (Nat.lt_succ_of_le (checked made).budget.valid.wrappers) input)

/-- info: 'Anna.ShapeDriver.recognize_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recognize_exact

def admits (src : Source S F) (c : Cache S) (s : S) (input : Input) : Result Bool :=
  Admission.check (src.cached s) (c.width s).longest input (recognize src s)

theorem admits_exact (made : Made src c s) (input : Input) :
    ∃ b, admits src c s input = ok b ∧ (b = true ↔ Search.Admits (src.writes s) input.val) := by
  obtain ⟨p, call, _, _, foreign⟩ := recognize_exact made input
  have allowed (h : Search.Admits (src.writes s) input.val) :
      Admission.Allowed (src.cached s) (c.width s).longest input := by
    obtain ⟨w, word, pre⟩ := h
    refine ⟨?_, fun b xs eq => ((sound (checked made).built).2 b).mpr ?_⟩
    · have size := (checked made).size.upper word
      rw [Overlap.sat, UScalar.max_USize_eq] at size
      exact le_trans (le_min input.property pre.length_le) size
    · obtain ⟨tail, rfl⟩ := pre
      rw [eq] at word
      exact ⟨xs ++ tail, word⟩
  unfold admits
  obtain ⟨yes, no⟩ := Admission.dispatch (src.cached s) (c.width s).longest input (recognize src s)
  by_cases ok : Admission.Allowed (src.cached s) (c.width s).longest input
  · rw [yes ok, Admission.recognize, call, bind_tc_ok]
    cases p with
    | Whole | Cut =>
      all_goals
        refine ⟨true, rfl, iff_of_true rfl ?_⟩
        exact Classical.byContradiction (fun h => by cases foreign.mpr h)
    | Foreign => exact ⟨false, rfl, iff_of_false (by decide) (foreign.mp rfl)⟩
  · exact ⟨false, no ok, iff_of_false (by decide) (fun h => ok (allowed h))⟩

/-- info: 'Anna.ShapeDriver.admits_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admits_exact

end Anna.ShapeDriver
