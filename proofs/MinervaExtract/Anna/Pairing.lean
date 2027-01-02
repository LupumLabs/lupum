import Anna.Enumeration
import Anna.Lists

/-! Resolve the shallow comparison selected by Rust. Only two lists
    or two records need information about the overlap of their children. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.kind anna.common anna.pair Anna.Paths Anna.Pairs Anna.Spellings Anna.Quoted

namespace Anna.Pairing

variable {S F : Type}

structure Calls (S F : Type) where
  item : S → S → Result Common
  records : Slice F → Slice F → Result Common

def resolve (calls : Calls S F) : Pair S F → Result Common
  | .Direct c => ok c
  | .Names xs ys =>
    Alternatives.fold xs (fun x => Alternatives.fold ys (fun y => Common.quoted x y))
  | .NameText xs n => Alternatives.fold xs (fun x => Common.name_text x n)
  | .NameHex xs n => Alternatives.fold xs (fun x => Common.name_hex x n)
  | .Lists m x n y => Common.lists (BuiltinFnOnce Unit Common) m n (fun _ => calls.item x y)
  | .Records xs ys => calls.records xs ys

def Summarizes (r : Result Common) (out : Outputs) : Prop :=
  ∃ c, r = ok c ∧ Implements out c

def Needed (src : Source S F) (calls : Calls S F) : Kind S F → Kind S F → Prop
  | .List m x, .List n y => 0 < min m.val n.val →
    Summarizes (calls.item x y) (both (src.writes x) (src.writes y))
  | .Record xs, .Record ys => Summarizes (calls.records xs ys)
      (both (Values src (.Record xs)) (Values src (.Record ys)))
  | _, _ => True

def Expanded (src : Source S F) : Kind S F → Prop
  | .Name keys => Alternatives.Valid keys
  | .List _ x => Lists.Elements (src.writes x)
  | .AnyOf _ | .Nullable _ => False
  | _ => True

structure Flat (src : Source S F) (k : Kind S F) : Prop where
  built : ∃ s, Built src s ∧ src.kind s = k
  direct : Expanded src k

variable {src : Source S F} {k a b : Kind S F}

private theorem facts (valid : Flat src k) :
    (∃ x, Values src k x) ∧
      ∀ d, Leads (Values src k) d → Tokens.Starts (fun v => Tokens.Allows (src.cached v)) k d := by
  obtain ⟨s, tree, rfl⟩ := valid.built
  obtain ⟨⟨b, xs, value⟩, ok⟩ := sound tree
  cases tree with
  | @node _ kind o eq stored fold spec _ _ =>
    obtain ⟨p, run, starts⟩ := Tokens.opening src.cached kind
    rw [stored] at run
    cases run
    rw [eq, ← spec]
    refine ⟨⟨b :: xs, value⟩, fun d h => (starts d).mp ?_⟩
    rw [← fold]
    exact (ok d).mpr h

private theorem nonempty (valid : Flat src k) : ¬ Values src k [] := by
  have direct := valid.direct
  cases k with
  | Text _ => exact id
  | Hex _ => rintro ⟨_, _, _, h⟩; cases h
  | Name _ => rintro ⟨_, _, h⟩; cases h
  | Bool => simp [Values, Numerals.BoolWord]
  | Count | Int =>
    simp [Values, Numerals.Integer, Numerals.Natural, Numerals.Positive]
  | List m v =>
    cases eq : m.val with
    | zero => simp [Values, eq, Lists.ListOf]
    | succ n => simp [Values, eq, Lists.ListOf, Lists.Branch]
  | Record _ => rintro ⟨_, h, _⟩; cases h
  | Nullable _ | AnyOf _ => exact False.elim direct

private theorem different (left : Flat src a) (right : Flat src b)
    (apart : ∀ d, Tokens.Starts (fun v => Tokens.Allows (src.cached v)) a d →
      ¬ Tokens.Starts (fun v => Tokens.Allows (src.cached v)) b d) :
    Summarizes (Common.diverge 0#usize) (both (Values src a) (Values src b)) := by
  obtain ⟨⟨x, hx⟩, startX⟩ := facts left
  obtain ⟨⟨y, hy⟩, startY⟩ := facts right
  have empty {u v z : Bytes} (pair : both (Values src a) (Values src b) u v)
      (l : z <+: u) (r : z <+: v) : z = [] := by
    cases z with
    | nil => rfl
    | cons d ds =>
      obtain ⟨t, rfl⟩ := l
      obtain ⟨w, rfl⟩ := r
      exact False.elim (apart d (startX d ⟨ds ++ t, pair.1⟩) (startY d ⟨ds ++ w, pair.2⟩))
  obtain ⟨c, run, stored⟩ := Overlap.diverge_exact (n := 0#usize)
    (length := 0) (Overlap.sat_val 0#usize).symm
  refine ⟨_, run, _, stored, Exact.different 0 ?_
    ⟨x, y, [], ⟨hx, hy⟩, List.nil_prefix, List.nil_prefix, rfl⟩ ?_⟩
  · intro u v z pair l r
    simp [empty pair l r]
  · intro u pair
    have eq := empty pair (List.prefix_refl _) (List.prefix_refl _)
    exact nonempty left (eq ▸ pair.1)

private theorem direct (calls : Calls S F) {out : Outputs} {r : Result Common}
    (h : Summarizes r out) :
    Summarizes ((do let c ← r; ok (Pair.Direct c)) >>= resolve calls) out := by
  obtain ⟨c, run, valid⟩ := h
  rw [run]
  exact ⟨c, rfl, valid⟩

private theorem reverse {u v : Search.Language} {r : Result Common} (h : Summarizes r (both u v)) :
    Summarizes r (both v u) := by
  obtain ⟨c, run, valid⟩ := h
  exact ⟨c, run, Alternatives.swap valid⟩

set_option maxHeartbeats 1200000 in
/-- All scalar comparisons and all mismatched kinds are closed.
    Equal container kinds delegate only the comparison they need. -/
theorem select_exact (calls : Calls S F) (left : Flat src a) (right : Flat src b)
    (children : Needed src calls a b) :
    Summarizes (select a b >>= resolve calls) (both (Values src a) (Values src b)) := by
  cases a <;> cases b
  case Text.Text m n => exact direct calls (texts m n)
  case Hex.Hex m n => exact direct calls (hexes m n)
  case Text.Hex m n => exact direct calls (text_hex m n)
  case Hex.Text m n => exact direct calls (reverse (text_hex n m))
  case Bool.Bool => exact direct calls Numerals.boolean_exact
  case Count.Count => exact direct calls (Numerals.integer_exact false false)
  case Count.Int => exact direct calls (Numerals.integer_exact false true)
  case Int.Count => exact direct calls (Numerals.integer_exact true false)
  case Int.Int => exact direct calls (Numerals.integer_exact true true)
  case Name.Name xs ys => exact Alternatives.names (xs := xs) (ys := ys) left.direct right.direct
  case Name.Text xs n => exact Alternatives.text (keys := xs) left.direct n
  case Name.Hex xs n => exact Alternatives.hex (keys := xs) left.direct n
  case Text.Name n xs => exact reverse (Alternatives.text (keys := xs) right.direct n)
  case Hex.Name n xs => exact reverse (Alternatives.hex (keys := xs) right.direct n)
  case List.List m x n y =>
    exact Lists.lists (BuiltinFnOnce Unit Common) (fun _ => calls.item x y)
      (a := src.writes x) (b := src.writes y) m n left.direct right.direct children
  case Record.Record => exact children
  all_goals
    first
    | exact False.elim left.direct
    | exact False.elim right.direct
    | refine direct calls (different left right ?_)
      intro d
      simp only [Tokens.Starts]
      omega

/-- info: 'Anna.Pairing.select_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_exact

end Anna.Pairing
