import Anna.ShapeConstruction
import Anna.ShapeProduct

/-! The stack pops alternatives in reverse declaration order. Null
    is handled separately. The fanout bound limits the flat slice. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.kind Anna.Paths Anna.Spellings Anna.ShapeConstruction Anna.ShapeLimits
open Anna.ShapeProduct (nullWord)

namespace Anna.ShapeChoices

variable {S F : Type} {src : Source S F} {c : Cache S} {s : S}

private theorem excludes (built : Built src s) (direct : Writers.Direct (src.kind s))
    {ds : Bytes} (w : src.writes s (110#u8 :: ds)) : False := by
  have allow := ((sound built).2 _).mpr ⟨ds, w⟩
  cases built with
  | @node _ k _ eq stored folded =>
    obtain ⟨o, read, start⟩ := Tokens.opening src.cached k
    rw [stored] at read
    cases read
    rw [folded] at allow
    have yes := (start _).mp allow
    rw [eq] at direct
    cases k <;> simp [Writers.Direct, Tokens.Starts] at direct yes

theorem only_null (built : Built src s) {ds : Bytes}
    (w : src.writes s (110#u8 :: ds)) : 110#u8 :: ds = nullWord := by
  induction built with
  | @node s k o eq stored fold spec live each ih =>
    have tree := Built.node eq stored fold spec live each
    cases k with
    | AnyOf vs =>
      rw [spec] at w
      obtain ⟨v, h, child⟩ := w
      exact ih v h child
    | Nullable v =>
      rw [spec] at w
      exact w.elim id (ih v rfl)
    | _ => exact (excludes tree (by rw [eq]; trivial) w).elim

/-- info: 'Anna.ShapeChoices.only_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms only_null

theorem null_exact (made : Made src c s) :
    ∃ yes, (anna.first.Rule.Json (src.cached s)).accepts 110#u8 = ok yes ∧
      (yes = true ↔ src.writes s nullWord) := by
  have tree := (checked made).built
  obtain ⟨yes, run, good⟩ := Heads.json_accepts (src.cached s) 110#u8
  refine ⟨yes, run, good.trans (((sound tree).2 _).trans ?_)⟩
  constructor
  · rintro ⟨ds, w⟩
    rwa [← only_null tree w]
  · exact fun w => ⟨_, w⟩

/-- info: 'Anna.ShapeChoices.null_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms null_exact

def leaves (src : Source S F) : Nat → S → List S
  | 0, _ => []
  | n + 1, v =>
    match src.kind v with
    | .Nullable w => leaves src n w
    | .AnyOf vs => vs.val.reverse.flatMap (leaves src n)
    | _ => [v]

structure Expanded (src : Source S F) (c : Cache S) (s : S) (xs : List S) : Prop where
  size : xs.length ≤ (c.cost s).fanout.val
  live : xs ≠ []
  member : ∀ v ∈ xs, Made src c v ∧ Writers.Direct (src.kind v) ∧
    (c.cost v).depth.val ≤ (c.cost s).depth.val ∧ ∀ w, src.writes v w → src.writes s w
  cover : ∀ w, src.writes s w → w = nullWord ∨ ∃ v ∈ xs, src.writes v w

private theorem leaf (made : Made src c s) (direct : Writers.Direct (src.kind s)) :
    Expanded src c s [s] := by
  refine ⟨(checked made).budget.valid.positive, by simp, ?_, ?_⟩
  · intro v h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨made, direct, le_rfl, fun _ => id⟩
  · exact fun _ h => .inr ⟨s, List.mem_cons_self, h⟩

private theorem count (f : S → List S) (cost : S → Cost) (vs : List S)
    (bound : ∀ v ∈ vs, (f v).length ≤ (cost v).fanout.val) :
    (vs.flatMap f).length ≤ ((vs.map cost).map fun t => t.fanout.val).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (bound v List.mem_cons_self) (ih fun _ h => bound _ (List.mem_cons_of_mem _ h))

private theorem expand (made : Made src c s) (fuel : Nat)
    (room : (c.cost s).wrappers.val < fuel) : Expanded src c s (leaves src fuel s) := by
  induction made generalizing fuel with
  | @node s k o eq spec keys charged stored fold size each ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have made := Made.node eq spec keys charged stored fold size each
      have valid := (checked made).budget
      rw [eq] at valid
      have child (v : S) (h : Child src k v) :
          Expanded src c v (leaves src n v) ∧ (c.cost v).depth.val ≤ (c.cost s).depth.val := by
        obtain ⟨d, w⟩ := valid.below v h
        exact ⟨ih v h n (by omega), by omega⟩
      simp only [leaves, eq]
      cases k with
      | Nullable v =>
        obtain ⟨e, depth⟩ := child v rfl
        have cost := ((wrap_exact (checked (each v rfl)).budget.valid.toBounded).accepted charged).2
        refine ⟨by rw [cost.fanout]; exact e.size, e.live, ?_, ?_⟩
        · intro x mem
          obtain ⟨good, direct, below, seen⟩ := e.member x mem
          exact ⟨good, direct, below.trans depth, fun w h => by rw [spec]; exact .inr (seen w h)⟩
        · rw [spec]
          exact fun w h => h.elim Or.inl (e.cover w)
      | AnyOf vs =>
        obtain ⟨start, acc, begin_, combined, finish⟩ := charged
        obtain ⟨_, _, startAt, okEmpty⟩ := initial
        rw [startAt] at begin_
        cases begin_
        have all : ∀ cost ∈ vs.val.map c.cost, Valid cost := by
          intro _ h
          obtain ⟨v, mem, rfl⟩ := List.mem_map.mp h
          exact (checked (each v mem)).budget.valid
        have folded := ((extend_exact true okEmpty all).accepted combined).2
        have wrapped := ((wrap_exact folded.bounded).accepted finish).2
        refine ⟨?_, ?_, ?_, ?_⟩
        · have le := count (leaves src n) c.cost vs.val.reverse (fun v h =>
            (child v (List.mem_reverse.mp h)).1.size)
          rw [wrapped.fanout, folded.fanout]
          simpa [total, weight, empty, List.map_reverse] using le
        · obtain ⟨v, _, vals⟩ := List.exists_cons_of_ne_nil (valid.nonempty vs rfl)
          have mem : v ∈ vs.val := by rw [vals]; exact List.mem_cons_self
          obtain ⟨x, _, val⟩ := List.exists_cons_of_ne_nil (child v mem).1.live
          have hit : x ∈ vs.val.reverse.flatMap (leaves src n) :=
            List.mem_flatMap.mpr ⟨v, List.mem_reverse.mpr mem, by rw [val]; exact List.mem_cons_self⟩
          intro empty_
          simp [empty_] at hit
        · intro x h
          obtain ⟨v, rev, mem⟩ := List.mem_flatMap.mp h
          obtain ⟨e, depth⟩ := child v (List.mem_reverse.mp rev)
          obtain ⟨good, direct, below, seen⟩ := e.member x mem
          exact ⟨good, direct, below.trans depth, fun w hx => by
            rw [spec]
            exact ⟨v, List.mem_reverse.mp rev, seen w hx⟩⟩
        · rw [spec]
          rintro w ⟨v, mem, word⟩
          rcases (child v mem).1.cover w word with done | ⟨x, h, written⟩
          · exact .inl done
          · exact .inr ⟨x, List.mem_flatMap.mpr ⟨v, List.mem_reverse.mpr mem, h⟩, written⟩
      | _ => exact leaf made (by rw [eq]; trivial)

def choices (src : Source S F) (s : S) : Result (Slice S) :=
  if fit : (leaves src 256 s).length ≤ Usize.max then ok ⟨_, fit⟩ else fail .maximumSizeExceeded

theorem choices_exact (made : Made src c s) :
    ∃ xs, choices src s = ok xs ∧ Expanded src c s xs.val := by
  have valid := (checked made).budget.valid
  have result := expand made 256 (Nat.lt_succ_of_le valid.wrappers)
  have cap : 256 ≤ Usize.max := by
    rw [← UScalar.max_USize_eq, UScalar.max, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp [*]
  have fit := result.size.trans (valid.fanout.trans cap)
  exact ⟨⟨_, fit⟩, dif_pos fit, result⟩

/-- info: 'Anna.ShapeChoices.choices_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms choices_exact

end Anna.ShapeChoices
