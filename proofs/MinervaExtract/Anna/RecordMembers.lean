import Anna.Writers
import Anna.RecordReads

/-! Writing both fields compares the two quoted keys, a colon, a value
    and the two remaining suffixes. The comma, if due, is common. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.common Anna.Paths Anna.Pairs Anna.Spellings Anna.Quoted
open Anna.Search (Language comparable)
open Anna.Overlap (sat_one)

namespace Anna.RecordMembers

variable {S F : Type} {src : Source S F} {x y : F} {xs ys : List F}

structure Valid (src : Source S F) (fs : List F) : Prop where
  plain : ∀ f ∈ fs, Alternatives.Plain (src.key f)
  live : ∀ f ∈ fs, ∃ v, src.writes (src.field f) v
  values : ∀ f ∈ fs, Lists.Elements (src.writes (src.field f))

theorem Valid.subset (valid : Valid src xs) (sub : ys ⊆ xs) : Valid src ys :=
  ⟨fun f h => valid.plain f (sub h), fun f h => valid.live f (sub h),
   fun f h => valid.values f (sub h)⟩

/-- info: 'Anna.RecordMembers.Valid.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Valid.subset

def Start (src : Source S F) : List F → Bool → Language
  | [], _ => fun w => w = [125#u8]
  | f :: fs, comma => fun w =>
    ∃ v rest, src.writes (src.field f) v ∧ Members src fs true rest ∧
      w = (if comma then [44#u8] else []) ++ wrap (raw (src.key f)) ++ 58#u8 :: (v ++ rest)

def Keys (src : Source S F) (x y : F) : Outputs :=
  both (Names.Name (raw (src.key x))) (Names.Name (raw (src.key y)))

def Stamped (src : Source S F) (x y : F) : Outputs :=
  join (Keys src x y) (fixed [58#u8])

def Fields (src : Source S F) (x y : F) : Outputs :=
  join (Stamped src x y) (both (src.writes (src.field x)) (src.writes (src.field y)))

private theorem same {a b : Bytes} (left : Alternatives.Plain (src.key x))
    (right : Alternatives.Plain (src.key y)) (h : Keys src x y a b)
    (pre : a <+: b ∨ b <+: a) : a = b := by
  obtain ⟨rfl, rfl⟩ := h
  have a := Writers.key left
  have b := Writers.key right
  exact pre.elim (Strings.prefix_free _ _ _ a b)
    (fun h => (Strings.prefix_free _ _ _ b a h).symm)

private theorem stamps {a b u v : Bytes} (left : Alternatives.Plain (src.key x))
    (right : Alternatives.Plain (src.key y)) (h : Stamped src x y a b)
    (eq : a ++ u = b ++ v) : a = b := by
  obtain ⟨k, l, _, _, pair, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
  have p : k <+: l ++ [58#u8] ++ v := eq ▸
    (List.prefix_append k _).trans (List.prefix_append _ u)
  rw [same left right pair (comparable p ((List.prefix_append _ _).trans (List.prefix_append _ _)))]

private theorem header {r : Outputs} (left : Alternatives.Plain (src.key x))
    (right : Alternatives.Plain (src.key y)) :
    Delimited (Keys src x y) r ∧ Delimited (Stamped src x y) r := by
  constructor
  · apply delimited
    intro a b u v k _
    constructor
    · intro d more eq
      have h := same left right k (.inl ⟨_, eq⟩)
      simp [h] at eq
    · intro d more eq
      have h := same left right k (.inr ⟨_, eq⟩)
      simp [h] at eq
  · apply delimited
    intro a b u v k _
    constructor
    · intro d more eq
      have h := stamps left right k (eq.trans (List.append_nil b).symm)
      simp [h] at eq
    · intro d more eq
      have h := stamps left right k ((List.append_nil a).trans eq.symm)
      simp [h] at eq

private theorem stop {a b u : Bytes}
    (first : Syntax.Element a) (second : Syntax.Element b) (tail : Members src xs true u) :
    Stops a b u := by
  rintro d more rfl pre
  obtain ⟨ys, rfl⟩ := pre
  have blocked := Syntax.element_limit first second
  obtain ⟨_, _, eq, rfl | rfl⟩ := RecordReads.first xs tail
  · cases eq
    exact blocked.1 rfl
  · cases eq
    exact blocked.2.2 rfl

private theorem separated (left : Valid src (x :: xs)) (right : Valid src (y :: ys)) :
    Delimited (Fields src x y) (both (Members src xs true) (Members src ys true)) := by
  apply delimited
  rintro _ _ u v ⟨a, b, p, q, k, ⟨w, z⟩, rfl, rfl⟩ ⟨l, r⟩
  have one := left.plain x List.mem_cons_self
  have two := right.plain y List.mem_cons_self
  have e := left.values x List.mem_cons_self w
  have f := right.values y List.mem_cons_self z
  constructor
  · intro d more eq
    rw [List.append_assoc] at eq
    have h := stamps one two k eq
    rw [h] at eq
    exact stop e f l d more (List.append_cancel_left eq)
  · intro d more eq
    rw [List.append_assoc] at eq
    have h := stamps one two k eq.symm
    rw [h] at eq
    exact stop f e r d more (List.append_cancel_left eq)

private theorem attach (a b : Bytes) :
    both (Start src (x :: xs) false) (Start src (y :: ys) false) a b ↔
    join (Fields src x y) (both (Members src xs true) (Members src ys true)) a b := by
  constructor
  · rintro ⟨⟨p, u, w, l, rfl⟩, ⟨q, v, z, r, rfl⟩⟩
    exact ⟨_, _, u, v, ⟨_, _, p, q, ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩,
      ⟨w, z⟩, rfl, rfl⟩, ⟨l, r⟩, by simp, by simp⟩
  · rintro ⟨_, _, u, v, ⟨_, _, p, q, ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩,
      ⟨w, z⟩, rfl, rfl⟩, ⟨l, r⟩, rfl, rfl⟩
    exact ⟨⟨p, u, w, l, by simp⟩, ⟨q, v, z, r, by simp⟩⟩

def Present (src : Source S F) (xs ys : List F) (comma : Bool) : Outputs :=
  both (Start src xs comma) (Start src ys comma)

def Remaining (src : Source S F) (xs ys : List F) (comma : Bool) : Outputs :=
  both (Members src xs comma) (Members src ys comma)

structure Stores (r : Bool → Outputs) (c : anna.table.Fields) : Prop where
  first : Implements (r false) c.first
  later : Implements (r true) c.later

private theorem leading (a b : Bytes) :
    Present src (x :: xs) (y :: ys) true a b ↔
      join (fixed [44#u8]) (Present src (x :: xs) (y :: ys) false) a b := by
  constructor
  · rintro ⟨⟨p, u, w, l, rfl⟩, ⟨q, v, z, r, rfl⟩⟩
    exact ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨⟨p, u, w, l, rfl⟩, ⟨q, v, z, r, rfl⟩⟩, rfl, rfl⟩
  · rintro ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨⟨p, u, w, l, rfl⟩, ⟨q, v, z, r, rfl⟩⟩, rfl, rfl⟩
    exact ⟨⟨p, u, w, l, rfl⟩, ⟨q, v, z, r, rfl⟩⟩

abbrev Compare (F : Type) := F × F → Result Common

def key (src : Source S F) (f : F) : Result anna.table.Key := ok ⟨src.key f, src.required f⟩

abbrev written (src : Source S F) (x y : F) (diagonal : Common)
    (compare : Compare F) :=
  anna.table.written (BuiltinFn _ _) (BuiltinFnMut _ _) x y diagonal (key src) compare

def Reads (src : Source S F) (compare : Compare F) (x y : F) : Prop :=
  ∃ c, compare (x, y) = ok c ∧
    Implements (both (src.writes (src.field x)) (src.writes (src.field y))) c

theorem written_exact (left : Valid src (x :: xs)) (right : Valid src (y :: ys))
    {diagonal : Common}
    (next : Implements (Remaining src xs ys true) diagonal)
    {compare : Compare F} (child : Reads src compare x y) :
    ∃ c, written src x y diagonal compare = ok (c, compare) ∧
      Stores (Present src (x :: xs) (y :: ys)) c := by
  have p := left.plain x List.mem_cons_self
  have q := right.plain y List.mem_cons_self
  obtain ⟨names, quote, good⟩ := Names.quoted (src.key x) (src.key y)
    (fun h => (p.plain _ h).2.1 rfl) (fun h => (q.plain _ h).2.1 rfl) p.fits
  obtain ⟨colon, equal, same⟩ := Overlap.equal_exact sat_one
  have mark : Implements (fixed [58#u8]) colon := ⟨_, same, literal _⟩
  obtain ⟨v, read, values⟩ := child
  obtain ⟨label, stamp, head⟩ := seq_exact good mark (header p q).1
  obtain ⟨field, payload, done⟩ := seq_exact head values (header p q).2
  obtain ⟨c, append, n, stored, pair⟩ := seq_exact done next (separated left right)
  have first : Implements (Present src (x :: xs) (y :: ys) false) c :=
    ⟨n, stored, pair.congr attach⟩
  obtain ⟨d, shift, m, cache, later⟩ := prepend_exact first (w := [44#u8]) sat_one
  refine ⟨⟨c, d⟩, ?_, first, m, cache, later.congr leading⟩
  simp only [written, anna.table.written, BuiltinFn, BuiltinFnMut, key, bind_tc_ok,
    quote, core.option.Option.is_some]
  cases h : names.whole with
  | some _ => simp only [Option.isSome, ite_true, equal, stamp, read, uncurry, payload, append,
      shift, bind_tc_ok]
  | none =>
    have skip (t : Common) : names.then t = ok names := by simp [Common.then, h]
    rw [skip] at stamp
    cases stamp
    rw [skip] at payload
    cases payload
    rw [skip] at append
    cases append
    simp [shift]

/-- info: 'Anna.RecordMembers.written_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms written_exact

end Anna.RecordMembers
