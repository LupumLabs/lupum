import Anna.Carriers

/-! A layout describes a length field only if the offset and all
    trailing widths are fixed, independently of the selected path. -/

set_option autoImplicit false

open Aeneas Aeneas.Std
open anna.prefix anna.wire Anna.Paths Anna.Construct Anna.Encodings

namespace Anna.FrameSpot

variable {S : Type} {src : Source S} {s : S} {fs : List S} {d n : Nat}
  {l : Layout} {size : Size} {count : Std.U32}

structure Spot where
  word : Word
  header : Nat
  trailer : Nat

def Spot.extend (n : Nat) (x : Spot) : Spot := { x with trailer := x.trailer + n }

/-- Width of a possibly empty sequence of fixed-width siblings. -/
def span (src : Source S) : List S → Option Nat
  | [] => some 0
  | x :: xs => if (src.size x).min.val = (src.size x).max.val then
      (span src xs).map ((src.size x).max.val + ·)
    else none

def record (src : Source S) (find : S → Nat → Option Spot) : List S → Nat → Option Spot
  | [], _ => none
  | x :: xs, offset =>
    if offset < (src.size x).max.val then
      (span src xs).bind fun t => (find x offset).map (Spot.extend t)
    else if (src.size x).min.val = (src.size x).max.val then
      record src find xs (offset - (src.size x).max.val)
    else none

def locate (src : Source S) : Nat → S → Nat → Option Spot
  | 0 => fun _ _ => none
  | d + 1 => fun s offset => match src.kind s with
    | .Frame h _ => if offset = 0 then some ⟨h.word, bytes h, 0⟩ else none
    | .Record fields => record src (locate src d) fields.val offset
    | _ => none

theorem span_exact (chain : Products.Chain (Built src d) fs l size n) :
    size.min.val ≤ size.max.val ∧
    span src fs = if size.min.val = size.max.val then some size.max.val else none := by
  induction chain with
  | empty => exact ⟨le_rfl, rfl⟩
  | @cons x xs a b head tail total cnt rest first later lo hi ih =>
    have ord := (certify first).bounded.1
    obtain ⟨le, exact_⟩ := ih
    rw [span, (stored first).1, exact_]
    refine ⟨by omega, ?_⟩
    split_ifs <;> simp_all
    omega

/-- info: 'Anna.FrameSpot.span_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms span_exact

/-- This is the coupled length on every encoding, with any
    complement included in the header rather than the payload. -/
def Locates (l : Layout) (offset : Nat) (x : Spot) : Prop :=
  ∀ p ys, Encodes l true p ys →
    ∃ (pre head payload tail : Bytes) (h : Length),
      ys = pre ++ (head ++ (payload ++ tail)) ∧ pre.length = offset ∧
      h.word = x.word ∧ head.length = x.header ∧ tail.length = x.trailer ∧
      Headers.Header h head payload.length

private theorem minimum (built : Built src d s l size count) {p : Nat} {ys : Bytes}
    (hit : Encodes l true p ys) : size.min.val ≤ ys.length := by
  have good := certify built
  have inside := good.complete p ys hit
  let path := U32.ofNatCore p (inside.trans count.hBounds)
  have val : path.val = p := U32.ofNatCore_val_eq _
  obtain ⟨_, _, bounds, range, _⟩ := good.path path (by rwa [val])
  rw [val] at range
  exact bounds.low.trans ((range.2 _).mpr ⟨ys, hit, rfl⟩).1

private theorem lengths (chain : Products.Chain (Built src d) fs l size n)
    {p : Nat} {ys : Bytes} (hit : Encodes l true p ys) :
    size.min.val ≤ ys.length ∧ ys.length ≤ size.max.val := by
  induction chain generalizing p ys with
  | empty =>
    have eq := hit.2.1
    exact ⟨eq.ge, eq.le⟩
  | cons first _ lo hi ih =>
    obtain ⟨_, _, _, _, _, rfl, x, y⟩ := hit
    have low := minimum first x
    have high := Carriers.limit (certify first) x
    have := ih y
    rw [List.length_append]
    omega

private theorem fields (chain : Products.Chain (Built src d) fs l size n)
    (child : ∀ {s a h c} (offset : Nat) (x : Spot), Built src d s a h c →
      locate src d s offset = some x → Locates a offset x)
    {offset : Nat} {x : Spot} (at_ : record src (locate src d) fs offset = some x) :
    Locates l offset x := by
  induction chain generalizing offset x with
  | empty => cases at_
  | @cons v vs a b head tail total cnt rest first later lo hi ih =>
    rw [record, (stored first).1] at at_
    intro p ys encoding
    obtain ⟨i, j, left, right, _, rfl, lhit, rhit⟩ := encoding
    split at at_
    · rw [(span_exact later).2] at at_
      split at at_ <;> simp only [Option.bind_some, Option.bind_none, Option.map_eq_some_iff,
        reduceCtorEq] at at_
      · rename_i fixed
        obtain ⟨loc, match_, rfl⟩ := at_
        obtain ⟨front, h, payload, t, field, rfl, pre, wh, len, end_, hdr⟩ :=
          child _ _ first match_ _ _ lhit
        have exact_ := lengths later rhit
        refine ⟨front, h, payload, t ++ right, field, by simp, pre, wh, len, ?_, hdr⟩
        rw [List.length_append, end_, Spot.extend]
        simp
        omega
    · split at at_
      · have low := minimum first lhit
        have high := Carriers.limit (certify first) lhit
        obtain ⟨front, h, payload, t, field, rfl, pre, wh, len, end_, hdr⟩ :=
          ih at_ _ _ rhit
        exact ⟨left ++ front, h, payload, t, field, by simp, by rw [List.length_append]; omega,
          wh, len, end_, hdr⟩
      · contradiction

theorem located (built : Built src d s l size count) {offset : Nat} {x : Spot}
    (match_ : locate src d s offset = some x) : Locates l offset x := by
  induction d generalizing s l size count offset x with
  | zero => cases built
  | succ d ih =>
    simp only [locate] at match_
    cases built with
    | frame entry inner bounds bounded fit =>
      rw [entry.kind] at match_
      simp only at match_
      split at match_ <;> simp only [Option.some.injEq, reduceCtorEq] at match_
      · subst x offset
        intro p ys hit
        rw [Wrapped.language] at hit
        obtain ⟨head, body, rfl, hdr, valid⟩ := hit
        exact ⟨[], head, body, [], _, by simp, rfl, rfl, (Headers.known hdr).1, rfl, hdr⟩
    | record entry chain fit =>
      rw [entry.kind] at match_
      exact fields chain (fun _ _ h eq => ih h eq) match_
    | _ => simp only [Entry.kind (by assumption), reduceCtorEq] at match_

/-- info: 'Anna.FrameSpot.located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms located

theorem fits (built : Built src d s l size count) {offset : Nat} {x : Spot}
    (match_ : locate src d s offset = some x) :
    offset + x.header + x.trailer ≤ size.max.val := by
  have good := certify built
  obtain ⟨p, ys, hit⟩ := Carriers.present good
  have bound := Carriers.limit good hit
  obtain ⟨pre, head, payload, tail, _, rfl, start, _, len, stop, _⟩ :=
    located built match_ p ys hit
  simp only [List.length_append] at bound
  omega

/-- info: 'Anna.FrameSpot.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fits

end Anna.FrameSpot
