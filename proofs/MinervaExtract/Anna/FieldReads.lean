import Anna.Keys

/-! Selecting one member of an ordered compact record. The current
    field is optional only until its complete key has matched. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Anna.Paths Anna.Search Anna.Spellings Anna.Quoted
open Anna.Integers (Input)
open Anna.Keys (header Compatible Decision Selection)

namespace Anna.FieldReads

variable {S F : Type} {src : Source S F} {f : F} {fs : List F} {comma : Bool}

def Fits (xs : Bytes) : Option Input → Language
  | none => fun w => xs <+: w ∧ xs.length < w.length
  | some tail => fun w => w ++ tail.val = xs

def Hit (a : Language) (xs : Bytes) (t : Option Input) :=
  ∃ w, a w ∧ Fits xs t w

private theorem fits_compatible {xs w : Bytes} {t : Option Input}
    (fits : Fits xs t w) : Compatible w xs := by
  cases t with
  | none => exact .inr fits.1
  | some tail => exact .inl ⟨_, fits⟩

private theorem compatible {x y z : Bytes} (a : x <+: y) (b : Compatible y z) :
    Compatible x z := b.elim (fun h => Or.inl (a.trans h)) (comparable a)

theorem prepend {xs w : Bytes} (front : Bytes) (t : Option Input) :
    Fits (front ++ xs) t (front ++ w) ↔ Fits xs t w := by
  cases t with
  | none =>
    constructor
    · rintro ⟨⟨ys, eq⟩, lt⟩
      rw [List.append_assoc] at eq
      exact ⟨⟨_, List.append_cancel_left eq⟩, by simpa using lt⟩
    · rintro ⟨pre, lt⟩
      exact ⟨append_left _ pre, by simpa⟩
  | some tail => simp [Fits]

/-- info: 'Anna.FieldReads.prepend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms prepend

private theorem distinct {a b : Str} (left : Alternatives.Plain a) (right : Alternatives.Plain b)
    (diff : raw a ≠ raw b) (rest : Bytes) :
    ¬ Compatible (header (raw a) comma) (header (raw b) comma ++ rest) := by
  let front := if comma then [44#u8] else []
  have free : Free (fun word => ∃ w, Strings.Quoted none w ∧ word = front ++ w) := by
    rintro _ _ ⟨x, q, rfl⟩ ⟨y, q', rfl⟩ ⟨s, same⟩
    rw [List.append_assoc] at same
    rw [Strings.prefix_free _ x y q q' ⟨s, List.append_cancel_left same⟩]
  have x := Writers.key left
  have y := Writers.key right
  intro eq
  have related : Compatible (front ++ wrap (raw a)) (front ++ wrap (raw b)) := by
    have p : front ++ wrap (raw a) <+: header (raw a) comma := List.prefix_append _ _
    have q : front ++ wrap (raw b) <+: header (raw b) comma ++ rest :=
      (List.prefix_append _ [58#u8]).trans (List.prefix_append _ _)
    rcases compatible p eq with h | h
    · exact comparable h q
    · exact .inr (q.trans h)
  have same : front ++ wrap (raw a) = front ++ wrap (raw b) := by
    rcases related with le | le
    · exact free _ _ ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ le
    · exact (free _ _ ⟨_, y, rfl⟩ ⟨_, x, rfl⟩ le).symm
  exact diff (List.append_cancel_right (List.cons.inj (List.append_cancel_left same)).2)

private theorem attach (label : Bytes) (comma : Bool) (rest : Bytes) :
    header label comma ++ rest =
      (if comma then [44#u8] else []) ++ wrap label ++ 58#u8 :: rest := by
  unfold header
  rw [List.append_assoc _ [58#u8] rest]
  rfl

private theorem later (plain : Alternatives.Plain (src.key f))
    (keys : ∀ g ∈ fs, Alternatives.Plain (src.key g))
    (unique : ∀ g ∈ fs, raw (src.key f) ≠ raw (src.key g))
    {word : Bytes} (members : Members src fs comma word) :
    ¬ Compatible (header (raw (src.key f)) comma) word := by
  induction fs with
  | nil =>
    change word = [125#u8] at members
    subst word
    cases comma <;> simp [Compatible, header, wrap, quote]
  | cons g gs ih =>
    rcases members with ⟨_, skipped⟩ | ⟨v, rest, _, _, rfl⟩
    · exact ih (fun h p => keys h (List.mem_cons_of_mem _ p))
        (fun h p => unique h (List.mem_cons_of_mem _ p)) skipped
    · rw [← attach]
      exact distinct plain (keys g List.mem_cons_self) (unique g List.mem_cons_self) (v ++ rest)

def Continuation (source : Source S F) (field : F) (others : List F) : Language :=
  Cat (source.writes (source.field field)) (Members source others true)

def Effect (source : Source S F) (field : F) (others : List F) (need : Bool)
    (xs : Bytes) (out : Selection) : Prop :=
  let original := Hit (Members source (field :: others) need) xs
  match out with
  | .Err .Foreign => ∀ t, ¬original t
  | .Err .Cut => original none ∧ ∀ tail, ¬original (some tail)
  | .Ok .Skip => ∀ t, original t ↔ Hit (Members source others need) xs t
  | .Ok (.Value start) => ∀ t, original t ↔ Hit (Continuation source field others) start.val t

private theorem split {xs : Bytes} {t : Option Input} :
    Hit (Members src (f :: fs) comma) xs t ↔
      (src.required f = false ∧ Hit (Members src fs comma) xs t) ∨
      ∃ w, Continuation src f fs w ∧ Fits xs t (header (raw (src.key f)) comma ++ w) := by
  constructor
  · rintro ⟨_, (⟨opt, rest⟩ | ⟨v, rest, hv, more, rfl⟩), fit⟩
    · exact .inl ⟨opt, _, rest, fit⟩
    · exact .inr ⟨_, ⟨v, rest, rfl, hv, more⟩, by rw [attach]; exact fit⟩
  · rintro (⟨opt, x, rest, fit⟩ | ⟨_, ⟨v, rest, rfl, hv, more⟩, fit⟩)
    · exact ⟨x, .inl ⟨opt, rest⟩, fit⟩
    · rw [attach] at fit
      exact ⟨_, .inr ⟨v, rest, hv, more, rfl⟩, fit⟩

private theorem effect (plain : Alternatives.Plain (src.key f))
    (keys : ∀ g ∈ fs, Alternatives.Plain (src.key g))
    (unique : ∀ g ∈ fs, raw (src.key f) ≠ raw (src.key g))
    (live : ∃ w, Continuation src f fs w)
    {xs : Bytes} {answer : Selection}
    (correct : Decision (src.required f) (header (raw (src.key f)) comma) xs answer) :
    Effect src f fs comma xs answer := by
  let key := header (raw (src.key f)) comma
  cases answer with
  | Err stop =>
    cases stop with
    | Foreign =>
      obtain ⟨required, bad⟩ := correct
      intro t h
      rcases split.mp h with ⟨opt, _⟩ | ⟨_, _, fit⟩
      · simp [required] at opt
      · exact bad (compatible (List.prefix_append _ _) (fits_compatible fit))
    | Cut =>
      obtain ⟨pre, lt⟩ := correct
      constructor
      · obtain ⟨w, whole⟩ := live
        exact split.mpr (.inr ⟨w, whole, pre.trans (List.prefix_append _ _),
          lt_of_lt_of_le lt (List.prefix_append _ w).length_le⟩)
      · intro tail hit
        rcases split.mp hit with ⟨_, word, h, same⟩ | ⟨w, _, same⟩
        · exact later plain keys unique h (.inr ((show word <+: xs from ⟨_, same⟩).trans pre))
        · have n := (show key ++ w <+: xs from ⟨_, same⟩).length_le
          rw [List.length_append] at n
          change xs.length < key.length at lt
          omega
  | Ok action =>
    cases action with
    | Skip =>
      obtain ⟨opt, bad⟩ := correct
      intro t
      rw [split]
      refine ⟨?_, fun h => .inl ⟨opt, h⟩⟩
      rintro (⟨_, h⟩ | ⟨w, _, fit⟩)
      · exact h
      · exact (bad (compatible (List.prefix_append _ w) (fits_compatible fit))).elim
    | Value start =>
      have eq : key ++ start.val = xs := correct
      subst xs
      intro t
      rw [split]
      constructor
      · rintro (⟨_, w, other, fit⟩ | ⟨w, emitted, fit⟩)
        · exact (later plain keys unique other
            (compatible (List.prefix_append key start.val) (Or.symm (fits_compatible fit)))).elim
        · exact ⟨w, emitted, (prepend key t).mp fit⟩
      · rintro ⟨w, emitted, fit⟩
        exact .inr ⟨w, emitted, (prepend key t).mpr fit⟩

/-- On any remaining suffix of the declared fields, the selected
    action preserves exactly the whole and unfinished record suffixes.
    The constructor checks distinct names before recognition. -/
theorem member_exact {s : S} {fields : Slice F}
    (limits : Writers.Limits src) (built : Built src s) (kind : src.kind s = .Record fields)
    (remaining : f :: fs <:+ fields.val)
    (unique : ∀ g ∈ fs, raw (src.key f) ≠ raw (src.key g))
    (comma : Bool) (input : Input) :
    ∃ answer, anna.spelling.key comma (src.required f) (src.key f) input = ok answer ∧
      Effect src f fs comma input.val answer := by
  have plain := limits.plain s
  rw [kind] at plain
  change ∀ g ∈ fields.val, Alternatives.Plain (src.key g) at plain
  have first := remaining.subset (show f ∈ f :: fs from List.mem_cons_self)
  have laterFields : ∀ g ∈ fs, g ∈ fields.val :=
    fun g mem => remaining.subset (List.mem_cons_of_mem _ mem)
  have live : ∀ g ∈ fields.val, ∃ v, src.writes (src.field g) v := by
    intro g h
    cases built with
    | node shape _ _ _ _ children =>
      rw [← shape, kind] at children
      obtain ⟨d, ys, valid⟩ := (sound (children _ ⟨g, h, rfl⟩)).1
      exact ⟨d :: ys, valid⟩
  obtain ⟨v, wrote⟩ := live f first
  obtain ⟨tail, more⟩ := members src fs (fun g mem => live g (laterFields g mem)) true
  obtain ⟨answer, run, good⟩ := Keys.key_exact comma (src.required f) (src.key f) input
  exact ⟨answer, run, effect (plain f first) (fun g mem => plain g (laterFields g mem))
    unique ⟨_, v, tail, rfl, wrote, more⟩ good⟩

/-- info: 'Anna.FieldReads.member_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms member_exact

end Anna.FieldReads
