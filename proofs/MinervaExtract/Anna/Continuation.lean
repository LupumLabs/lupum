import Anna.NumericPrefixes
import Anna.FlatReads

/-! A list or record supplies a nondigit delimiter after a complete
    child. A shorter complete integer may still be waiting for it. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Anna.Paths Anna.Spellings Anna.FieldReads
open Anna.Integers (Input Reply Stopped)
open Anna.Search (Language Cat comparable)

namespace Anna.Continuation

structure Delimited (a : Language) : Prop where
  live : ∃ w, a w
  nonempty : ∀ ⦃w⦄, a w → w ≠ []
  stop : ∀ ⦃d ds⦄, a (d :: ds) → ¬Numbers.Digit d

def Next (a : Language) (r : Reply) (t : Option Input) : Prop :=
  match r with
  | .Err _ => False
  | .Ok none => t = none
  | .Ok (some rest) => Hit a rest.val t

variable {S F : Type} {src : Source S F} {s : S} {a : Language} {input : Input} {r : Reply}

private theorem suffix (h : Delimited a) {x y rest : Bytes}
    (first : src.writes s x) (last : a y)
    (split : x ++ rest = input.val) (connected : rest <+: y ∨ y <+: rest)
    (read : ShapeReads.Reads (src.writes s) input.val r) :
    ∃ tail : Input, r = .Ok (some tail) ∧ tail.val = rest := by
  have stop : Stopped rest := by
    cases rest with
    | nil => trivial
    | cons d ds =>
      cases y with
      | nil => exact (h.nonempty last rfl).elim
      | cons b bs =>
        have eq : d = b := connected.elim (fun p => (List.cons_prefix_cons.mp p).1)
          (fun p => (List.cons_prefix_cons.mp p).1.symm)
        subst d
        exact h.stop last
  have fit := input.property
  rw [← split, List.length_append] at fit
  let tail : Input := ⟨rest, by omega⟩
  exact ⟨tail, (read _).mpr ⟨x, first, split, fun _ => stop⟩, rfl⟩

private def empty : Input := ⟨[], Nat.zero_le _⟩

theorem next_iff (built : Built src s) (h : Delimited a)
    (read : ShapeReads.Reads (src.writes s) input.val r) (t : Option Input) :
    Hit (Cat (src.writes s) a) input.val t ↔ Next a r t := by
  constructor
  · rintro ⟨_, ⟨x, y, rfl, first, last⟩, fit⟩
    cases t with
    | some tail =>
      change x ++ y ++ tail.val = input.val at fit
      rw [List.append_assoc] at fit
      obtain ⟨rest, eq, val⟩ := suffix h first last fit (.inr (List.prefix_append _ _)) read
      rw [eq]
      exact ⟨y, last, val.symm⟩
    | none =>
      obtain ⟨pre, lt⟩ := fit
      rcases comparable pre (List.prefix_append x y) with early | later
      · rcases (ShapeReads.admits built input.val).mp ⟨x, first, early⟩ with whole | cut
        · have done : r = .Ok (some empty) :=
            (read _).mpr ⟨_, whole, List.append_nil _, fun _ => trivial⟩
          rw [done]
          exact ⟨y, last, List.nil_prefix, List.length_pos_iff.mpr (h.nonempty last)⟩
        · rw [(read _).mpr cut]
          rfl
      · obtain ⟨rest, eq⟩ := later
        rw [← eq] at pre lt
        have part : rest <+: y := by
          obtain ⟨more, p⟩ := pre
          rw [List.append_assoc] at p
          exact ⟨more, List.append_cancel_left p⟩
        obtain ⟨tail, run, val⟩ := suffix h first last eq (.inl part) read
        rw [run]
        change Hit a tail.val none
        rw [val]
        exact ⟨y, last, part, by simpa using lt⟩
  · intro more
    cases r with
    | Err => exact more.elim
    | Ok result =>
      obtain ⟨x, first, hit⟩ := (read result).mp rfl
      cases result with
      | none =>
        change t = none at more
        subst t
        obtain ⟨y, last⟩ := h.live
        exact ⟨_, ⟨x, y, rfl, first, last⟩, hit.1.trans (List.prefix_append _ _),
          lt_of_lt_of_le hit.2.1 (List.prefix_append _ y).length_le⟩
      | some tail =>
        change Hit a tail.val t at more
        obtain ⟨y, last, fit⟩ := more
        refine ⟨_, ⟨x, y, rfl, first, last⟩, ?_⟩
        rw [← hit.1]
        cases t with
        | none => exact ⟨Search.append_left _ fit.1, by simpa using fit.2⟩
        | some rest => exact (List.append_assoc _ _ _).trans (congrArg (x ++ ·) fit)

/-- info: 'Anna.Continuation.next_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_iff

end Anna.Continuation
