import Anna.Nesting
import Anna.Pairing
import Anna.Objects

/-! The const constructors bound container depth and reject names and
    keys that would require escaping. Wrappers consume no JSON depth. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.kind Anna.Paths Anna.Spellings Anna.Pairing

namespace Anna.Writers

variable {S F : Type} {src : Source S F} {s : S} {k : Kind S F}

def level : Kind S F → Nat
  | .Record _ | .List .. => 1
  | _ => 0

def Plain (source : Source S F) : Kind S F → Prop
  | .Name keys => ∀ key ∈ keys.val, Alternatives.Plain key
  | .Record fs => ∀ f ∈ fs.val, Alternatives.Plain (source.key f)
  | _ => True

structure Limits (source : Source S F) where
  depth : S → Nat
  fits : ∀ v, depth v ≤ 127
  here : ∀ v, level (source.kind v) ≤ depth v
  below : ∀ v child, Child source (source.kind v) child →
    depth child + level (source.kind v) ≤ depth v
  plain : ∀ v, Plain source (source.kind v)

private theorem node {d : Nat} (plain : Plain src k) (space : level k ≤ d)
    (children : ∀ v, Child src k v → ∀ x, src.writes v x → Written (d - level k) x)
    {xs : Bytes} (value : Values src k xs) : Written d xs := by
  cases k with
  | Text _ => exact .atom (.inl (string value))
  | Hex _ =>
    obtain ⟨_, digits, _, rfl⟩ := value
    exact .atom (.inl (string (Quoted.hex_string digits le_rfl)))
  | Name keys =>
    obtain ⟨name_, mem, same⟩ := value
    change xs = _ at same
    subst xs
    exact .atom (.inl (key (plain name_ mem)))
  | Bool =>
    rcases value with rfl | rfl
    · exact .atom (.inr (.inl rfl))
    · exact .atom (.inr (.inr (.inl rfl)))
  | Count | Int => exact integer value
  | List n v =>
    change 1 ≤ d at space
    exact (list (d := d - 1) (n := n.val) (children v rfl) value).raise (by omega)
  | Record fs =>
    obtain ⟨body, rfl, members⟩ := value
    change 1 ≤ d at space
    exact (record (src := src) (fs := fs.val) (d := d - 1) plain
      (fun f mem => children _ ⟨f, mem, rfl⟩) members).raise (by omega)
  | Nullable v =>
    rcases value with rfl | h
    · exact .atom (.inr (.inr (.inr (.inl rfl))))
    · exact children v rfl _ h
  | AnyOf vs =>
    obtain ⟨v, mem, h⟩ := value
    exact children v mem _ h

/-- Every spelling fits even when inserted into an enclosing container
    that leaves only the shape's declared depth available. -/
theorem written (limits : Limits src) (built : Built src s) :
    ∀ xs, src.writes s xs → Written (limits.depth s) xs := by
  induction built with
  | @node s k _ kind _ _ spec _ _ ih =>
    intro xs value
    rw [spec] at value
    apply node (kind ▸ limits.plain s : Plain src k) (by rw [← kind]; exact limits.here s) _ value
    intro v child x h
    have lt := limits.below s v (by rwa [kind])
    rw [kind] at lt
    exact (ih v child x h).raise (by omega)

/-- info: 'Anna.Writers.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms written

theorem elements (limits : Limits src) (built : Built src s) : Lists.Elements (src.writes s) :=
  fun {_} h => (written limits built _ h).element (limits.fits s)

/-- info: 'Anna.Writers.elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms elements

def Direct : Kind S F → Prop
  | .AnyOf _ | .Nullable _ => False
  | _ => True

private theorem flat (limits : Limits src) (built : Built src s) (direct : Direct (src.kind s)) :
    Flat src (src.kind s) := by
  refine ⟨⟨s, built, rfl⟩, ?_⟩
  have plain := limits.plain s
  cases built with
  | @node _ k _ eq _ _ _ live children =>
    rw [eq] at plain direct ⊢
    cases k with
    | List _ v => exact elements limits (children v rfl)
    | Name _ => exact ⟨live, plain⟩
    | AnyOf _ | Nullable _ => exact False.elim direct
    | _ => trivial

private theorem spelling (built : Built src s) : src.writes s = Values src (src.kind s) := by
  cases built with
  | node h _ _ spec _ _ => rwa [h]

/-- For a pair of unwrapped shapes only matching containers need
    an overlap result from the driver. Item syntax follows from construction. -/
theorem pair {a b : S} (limits : Limits src) (calls : Calls S F)
    (left : Built src a) (right : Built src b)
    (x : Direct (src.kind a)) (y : Direct (src.kind b))
    (children : Needed src calls (src.kind a) (src.kind b)) :
    Summarizes (anna.pair.select (src.kind a) (src.kind b) >>= resolve calls)
      (Pairs.both (src.writes a) (src.writes b)) := by
  rw [spelling left, spelling right]
  exact select_exact calls (flat limits left x) (flat limits right y) children

/-- info: 'Anna.Writers.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair

theorem object (limits : Limits src) (built : Built src s) {fs : Slice F}
    (kind : src.kind s = .Record fs) {xs : Bytes} (value : src.writes s xs) :
    Grammar.Object xs := by
  have element := elements limits built value
  rw [spelling built, kind] at value
  obtain ⟨rest, rfl, _⟩ := value
  rcases element with atom | ⟨eq, _⟩ | record
  · have first := Atoms.head atom
    simp [Numbers.Digit] at first
  · cases eq
  · exact record

/-- info: 'Anna.Writers.object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms object

/-- On a record with the supplied opening, the extracted object
    reader accepts every cut and rejects the whole and its extensions. -/
theorem cut_record (limits : Limits src) (built : Built src s) {fs : Slice F}
    (kind : src.kind s = .Record fs) {xs : Bytes} (value : src.writes s xs)
    (opening input : Slice Std.U8) (start : opening.val <+: xs)
    (same : input.val <+: xs ∨ xs <+: input.val) :
    anna.json.cut_short opening input = ok (decide (input.val.length < xs.length)) := by
  have whole := object limits built kind value
  by_cases short : input.val.length < xs.length
  · have pre := same.resolve_right (fun h => short.not_ge h.length_le)
    obtain ⟨_, run, yes⟩ := Objects.cut_short_exact opening input
    rw [run, yes.mpr ⟨Search.comparable start pre, xs, whole, pre, short⟩, decide_eq_true short]
  have pre : xs <+: input.val := by
    rcases same with pre | pre
    · rw [pre.eq_of_length (by have le := pre.length_le; omega)]
    · exact pre
  rw [decide_eq_false short]
  exact Objects.complete_rejected opening input whole pre

/-- info: 'Anna.Writers.cut_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_record

end Anna.Writers
