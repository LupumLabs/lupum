import Anna.Enumeration

/-! A writer value consumes only its own nesting budget. The caller
    supplies the enclosing stack and the bytes after the value. -/

set_option autoImplicit false

open Aeneas Aeneas.Std
open anna.json Anna.Paths Anna.Search Anna.Grammar Anna.Atoms Anna.Numerals
open Anna.Spellings

namespace Anna.Writers

def opener (array : Bool) : Std.U8 := if array then 91#u8 else 123#u8

inductive Written (depth : Nat) : Language
  | atom {xs : Bytes} (value : Atom xs) : Written depth xs
  | container (array : Bool) {body : Bytes} (positive : 0 < depth)
      (rest : ∀ {s : List Bool} {ys : Bytes}, s.length + depth ≤ 127 →
        Rest s .Next ys → Rest (array :: s) (first array) (body ++ ys)) :
      Written depth (opener array :: body)

variable {d e : Nat} {xs ys : Bytes} {s : List Bool} {w : Want}

theorem Written.raise (value : Written d xs) (le : d ≤ e) : Written e xs := by
  cases value with
  | atom h => exact .atom h
  | container a pos tail => exact .container a (by omega) fun room => tail (by omega)

/-- info: 'Anna.Writers.Written.raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Written.raise

theorem Written.put (value : Written d xs) (room : s.length + d ≤ 127) (want : Value w)
    (tail : Rest s .Next ys) : Rest s w (xs ++ ys) := by
  cases value with
  | atom h => exact .scalar want h tail
  | container a pos after =>
    cases a with
    | true => exact .array want (by omega) (after room tail)
    | false => exact .object want (by omega) (after room tail)

/-- info: 'Anna.Writers.Written.put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Written.put

theorem Written.element (value : Written d xs) (cap : d ≤ 127) : Syntax.Element xs := by
  cases value with
  | atom h =>
    cases xs with
    | nil => exact (Atoms.nonempty h).elim
    | cons => exact .inl h
  | container a _ after =>
    have closed := after (s := []) (by simpa) .done
    rw [List.append_nil] at closed
    cases a with
    | true => exact .inr (.inl ⟨rfl, closed⟩)
    | false => exact .inr (.inr ⟨rfl, closed⟩)

/-- info: 'Anna.Writers.Written.element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Written.element

private theorem digits (xs : Bytes) (valid : ∀ d ∈ xs, Numbers.Digit d) :
    Numbers.Digits (Numbers.Fraction (Numbers.Exponent Numbers.End)) xs := by
  induction xs with
  | nil => exact .stop (.inl (.inl rfl))
  | cons b xs ih =>
    exact .more (valid _ List.mem_cons_self) (ih (fun x mem => valid x (List.mem_cons_of_mem _ mem)))

private theorem natural {limit : Nat} (h : Natural limit xs) :
    Numbers.Unsigned (Numbers.Fraction (Numbers.Exponent Numbers.End)) xs := by
  rcases h with rfl | ⟨b, tail, rfl, lo, hi, more, _⟩
  · exact .inl ⟨rfl, .inl (.inl rfl)⟩
  · exact .inr ⟨⟨lo, hi⟩, digits tail more⟩

theorem integer {signed : Bool} (h : Integer signed xs) : Written d xs := by
  refine .atom (.inr (.inr (.inr (.inr ?_))))
  cases signed with
  | false => exact .inl (natural h)
  | true =>
    change Natural _ xs ∨ _ at h
    rcases h with nonneg | ⟨ds, rfl, pos⟩
    · exact .inl (natural nonneg)
    · exact .inr ⟨rfl, natural (.inr pos)⟩

/-- info: 'Anna.Writers.integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integer

private theorem body {cap : Option Nat} (h : Strings.Body cap xs) : Strings.Body none xs := by
  induction h with
  | close => exact .close
  | more _ c _ ih => exact .more (by simp) c ih

theorem string {n : Nat} (h : Quoted.StringOf n xs) : Strings.Quoted none xs := by
  cases xs with
  | nil => exact False.elim h
  | cons => exact ⟨h.1, body h.2⟩

/-- info: 'Anna.Writers.string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms string

theorem key {k : Str} (plain : Alternatives.Plain k) : Strings.Quoted none (Quoted.wrap (raw k)) :=
  string ((Names.plain_of_text plain.text plain.plain).fits le_rfl)

/-- info: 'Anna.Writers.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms key

variable {a : Language} {n : Nat}

private theorem items (write : ∀ x, a x → Written d x)
    (h : Lists.Rest a n xs) (room : (true :: s).length + d ≤ 127)
    (tail : Rest s .Next ys) : Rest (true :: s) .Next (xs ++ ys) := by
  induction n generalizing xs with
  | zero =>
    change xs = _ at h
    subst xs
    exact .close (.inl rfl) tail
  | succ n ih =>
    rcases h with rfl | ⟨x, more, item, rest, rfl⟩
    · exact .close (.inl rfl) tail
    · rw [List.cons_append, List.append_assoc]
      exact .comma ((write x item).put room (.inl rfl) (ih rest))

theorem list (write : ∀ x, a x → Written d x) (h : Lists.ListOf a n xs) :
    Written (d + 1) xs := by
  have empty : Written (d + 1) [91#u8, 93#u8] :=
    .container true (by omega) (fun _ tail => .close (.inr (.inr rfl)) tail)
  cases n with
  | zero => exact (show xs = _ from h).symm ▸ empty
  | succ n =>
    rcases h with rfl | ⟨x, more, item, rest, rfl⟩
    · exact empty
    · apply Written.container true (by omega)
      intro s ys room tail
      have fit : (true :: s).length + d ≤ 127 := by rw [List.length_cons]; omega
      rw [List.append_assoc]
      exact (write x item).put fit (.inr rfl) (items write rest fit tail)

/-- info: 'Anna.Writers.list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms list

variable {S F : Type} {src : Source S F} {fs : List F}

private theorem members (plain : ∀ f ∈ fs, Alternatives.Plain (src.key f))
    (write : ∀ f ∈ fs, ∀ x, src.writes (src.field f) x → Written d x)
    {comma : Bool} (h : Members src fs comma xs) (room : (false :: s).length + d ≤ 127)
    (tail : Rest s .Next ys) :
    Rest (false :: s) (if comma then .Next else .KeyOrEnd) (xs ++ ys) := by
  induction fs generalizing comma xs with
  | nil =>
    change xs = _ at h
    subst xs
    apply Rest.close _ tail
    cases comma <;> simp [Endable]
  | cons f fs ih =>
    have next {xs : Bytes} {comma : Bool} (rest : Members src fs comma xs) :=
      ih (fun g mem => plain g (by simp [mem])) (fun g mem => write g (by simp [mem])) rest
    rcases h with ⟨_, rest⟩ | ⟨x, more, value, rest, rfl⟩
    · exact next rest
    have colon := Rest.colon ((write f List.mem_cons_self x value).put room (.inl rfl) (next rest))
    have quotedKey := key (plain f List.mem_cons_self)
    cases comma <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.nil_append,
      List.cons_append, List.append_assoc]
    · exact .key (.inr rfl) quotedKey colon
    · exact .comma (.key (.inl rfl) quotedKey colon)

theorem record (plain : ∀ f ∈ fs, Alternatives.Plain (src.key f))
    (write : ∀ f ∈ fs, ∀ x, src.writes (src.field f) x → Written d x)
    (h : Members src fs false xs) : Written (d + 1) (123#u8 :: xs) := by
  apply Written.container false (by omega)
  intro s ys room tail
  exact members plain write h (by rw [List.length_cons]; omega) tail

/-- info: 'Anna.Writers.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms record

end Anna.Writers
