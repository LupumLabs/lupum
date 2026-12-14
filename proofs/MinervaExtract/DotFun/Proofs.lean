/- Contract-relative proof layer for the extracted `DotFun::insert`. -/
import DotFun.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace DotFun

abbrev Key := minerva.metis.dot.Dot
abbrev Store (V : Type) := minerva.metis.dot_fun.DotFun V

private theorem containsBorrowed_eq_seek {V : Type} (query : Key)
    (entries : List (Key × V)) :
    DotFun.CollectionModel.containsBorrowed
        (core.borrow.Borrow.Blanket Key) minerva.metis.dot.Dot.Insts.CoreCmpOrd
        query entries = (do
      let (_, found, _) ← VersionVector.CollectionModel.seek
        minerva.metis.dot.Dot.Insts.CoreCmpOrd query entries
      ok found.isSome) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      simp only [DotFun.CollectionModel.containsBorrowed,
        VersionVector.CollectionModel.seek,
        core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow,
        bind_tc_ok]
      generalize hcmp : minerva.metis.dot.Dot.Insts.CoreCmpOrd.cmp query heldKey = result
      cases result with
      | fail error => rfl
      | div => rfl
      | ok ordering =>
          cases ordering <;> simp [ih]

/-- Exact policy theorem for the source-selected insertion root. A present key
    is refused with the held map unchanged; an absent key receives the new
    payload at the ordered insertion point. This is refusal, not compression,
    and the theorem makes no claim that the consumed rejected payload is
    returned to the Rust caller. -/
theorem insert_policy {V : Type} (store : Store V) (dot : Key) (value : V) :
    minerva.metis.dot_fun.dot_fun_insert_extraction_root store dot value = (do
      let (before, found, after) ← VersionVector.CollectionModel.seek
        minerva.metis.dot.Dot.Insts.CoreCmpOrd dot store.entries.entries
      match found with
      | some _ => ok (store, false)
      | none => ok ({ entries := { entries := before ++ (dot, value) :: after } }, true)) := by
  unfold minerva.metis.dot_fun.dot_fun_insert_extraction_root
    minerva.metis.dot_fun.DotFun.insert
    alloc.collections.btree.map.BTreeMap.contains_key
  rw [containsBorrowed_eq_seek]
  generalize hseek : VersionVector.CollectionModel.seek
    minerva.metis.dot.Dot.Insts.CoreCmpOrd dot store.entries.entries = result
  cases result with
  | fail error => rfl
  | div => rfl
  | ok split =>
      rcases split with ⟨before, found, after⟩
      cases found <;>
        simp [hseek, alloc.collections.btree.map.BTreeMap.insert]

/-- A duplicate occurrence identity cannot overwrite its held payload. -/
theorem insert_refuses_present {V : Type} (store : Store V) (dot : Key)
    (value held : V) (before after : List (Key × V))
    (hPresent : VersionVector.CollectionModel.seek
      minerva.metis.dot.Dot.Insts.CoreCmpOrd dot store.entries.entries =
        ok (before, some held, after)) :
    minerva.metis.dot_fun.dot_fun_insert_extraction_root store dot value =
      ok (store, false) := by
  rw [insert_policy, hPresent]
  rfl

/-- A fresh occurrence identity is inserted and reports success. -/
theorem insert_accepts_absent {V : Type} (store : Store V) (dot : Key)
    (value : V) (before after : List (Key × V))
    (hAbsent : VersionVector.CollectionModel.seek
      minerva.metis.dot.Dot.Insts.CoreCmpOrd dot store.entries.entries =
        ok (before, none, after)) :
    minerva.metis.dot_fun.dot_fun_insert_extraction_root store dot value =
      ok ({ entries := { entries := before ++ (dot, value) :: after } }, true) := by
  rw [insert_policy, hAbsent]
  rfl

/-- info: 'DotFun.insert_policy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DotFun.insert_policy

/-- info: 'DotFun.insert_refuses_present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DotFun.insert_refuses_present

/-- info: 'DotFun.insert_accepts_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DotFun.insert_accepts_absent

end DotFun
