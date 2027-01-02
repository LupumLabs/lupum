import Anna.Packets
import Anna.Payloads
import Anna.Fields

/-! A counted byte field selects a fixed-width payload. Locating
    defers the content test but never the length or its bounds. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open core.result.Result.Insts
open anna.wire anna.paths anna.prefix
open Anna.Paths Anna.Nodes Anna.Encodings Anna.Headers Anna.Search
open Anna.Records Anna.Budgets Anna.Selectors Anna.Packets Anna.Payloads

namespace Anna.Counted

def field (p : Payload) (live : Live p) (n : Nat) : Field :=
  ⟨n, Accepts p, fun _ => True, fun _ _ => trivial, inhabited live n⟩

def layout (w : Word) (p : Payload) (live : Live p) (size : Size) : Layout :=
  let h : Length := ⟨w, false⟩
  .select (bytes h) (fun head =>
      Header h head (declared h head) ∧ Contains size (declared h head))
    (fun head => .field (field p live (declared h head))) (fun _ => 0)

def Data (p : Payload) (size : Size) (v : Bool) : Language :=
  fun xs => Contains size xs.length ∧ (if v then Accepts p xs else True)

theorem language (w : Word) (p : Payload) (live : Live p) (size : Size) (v : Bool) :
    Encodes (layout w p live size) v 0 = Enclosed ⟨w, false⟩ (Data p size v) := by
  funext xs
  apply propext
  simp only [layout, Encodes, field, Nat.zero_add]
  constructor
  · rintro ⟨head, body, _, _, ⟨valid, allowed⟩, _, rfl, _, len, good⟩
    exact ⟨head, body, rfl, by rwa [len], by rwa [len], good⟩
  · rintro ⟨head, body, rfl, valid, allowed, good⟩
    obtain ⟨len, sizeEq⟩ := known valid
    exact ⟨head, body, 0, len, ⟨by rwa [sizeEq], by rwa [sizeEq]⟩, rfl, rfl, rfl, sizeEq.symm, good⟩

/-- info: 'Anna.Counted.language' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms language

private theorem span {p : Payload} {size : Size} (live : Live p)
    (ordered : size.min.val ≤ size.max.val) (v : Bool) : Spans (Data p size v) size := by
  refine ⟨ordered, ?_⟩
  intro k
  constructor
  · intro fits
    obtain ⟨xs, rfl, good⟩ := inhabited live k
    exact ⟨xs, ⟨fits, by cases v <;> simp [good]⟩, rfl⟩
  · rintro ⟨xs, h, rfl⟩
    exact h.1

private theorem allowed {p : Payload} {size : Size} {k : Std.Usize}
    (fit : Contains size k.val) (v : Bool) :
    Restrict (Data p size v) (fixed k) =
      Fields.Fixed k.val (fun xs => if v then Accepts p xs else True) := by
  funext xs
  apply propext
  constructor
  · rintro ⟨⟨_, good⟩, lo, hi⟩
    exact ⟨Nat.le_antisymm hi lo, good⟩
  · rintro ⟨len, good⟩
    exact ⟨⟨by rwa [len], good⟩, len.ge, len.le⟩

private theorem scan {S : Type} {ops : Scan S} {s : S} {w : Word} {p : Payload}
    {total size : Size} (view : View ops s (.Counted w p) total 1#u32) (live : Live p)
    (ordered : size.min.val ≤ size.max.val) (bounds : Raised (width w).val size total)
    (fit : size.max.val < 256 ^ (width w).val) :
    Scans ops s (layout w p live size) 0#u32 total := by
  intro pass budget input low ord high
  obtain ⟨hw, hl, _⟩ := word w
  obtain ⟨room, remove, lo, order, hi, trim⟩ := narrow bounds low ord high
  let h : Length := ⟨w, false⟩
  have eq := read h input room
  change h.read input room = anna.prefix.length (little w) (width w) false input room at eq
  rw [view.read, show (0#u32).val = 0 from rfl, language]
  apply Packets.scan (h := h) (n := width w) rfl (span live ordered (checks pass)) lo order hi fit trim
  · intro e fail
    rw [eq] at fail
    simp only [Kind.scan, hw, hl, remove, fail, bind_tc_ok, CoreOpsTry.branch,
      CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  · intro k count good sub get
    rw [eq] at count
    unfold Suffix at get
    have fits : Contains size k.val := ⟨lo.trans good.1, good.2.trans hi⟩
    rw [allowed fits]
    simp only [Kind.scan, hw, hl, remove, count, bind_tc_ok, CoreOpsTry.branch, get]
    cases pass with
    | Locate =>
      obtain ⟨r, run, valid⟩ := Fields.take_read k sub
      have same : Fields.Fixed k.val (fun xs => if checks .Locate then Accepts p xs else True) =
          fun xs => xs.length = k.val := by
        funext xs
        simp [Fields.Fixed, checks]
      rw [same]
      refine ⟨r, valid, ?_⟩
      cases r <;> simp only [Moved, bind_tc_ok, Bool.false_eq_true, ite_false, run,
        CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    | Verify =>
      obtain ⟨front, getFront, val⟩ := Words.leading_exact k sub
      have le : front.val.length ≤ k.val := by rw [val, List.length_take]; omega
      obtain ⟨yes, call, exact_⟩ := exact_room p live front k le
      rw [val] at exact_
      obtain ⟨r, run, valid⟩ := Fields.checked_take k sub (Accepts p) yes exact_
      simp only [checks, ite_true, bind_tc_ok, getFront, call]
      refine ⟨r, valid, ?_⟩
      cases yes with
      | true =>
        simp only [ite_true] at run
        cases r <;> simp only [Moved, ite_true, run, bind_tc_ok,
          CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      | false =>
        simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at run
        subst r
        rfl

theorem certify {S : Type} {ops : Scan S} {s : S} {w : Word} {p : Payload} {total size : Size}
    (view : View ops s (.Counted w p) total 1#u32) (live : Live p)
    (ordered : size.min.val ≤ size.max.val) (bounds : Raised (width w).val size total)
    (fit : size.max.val < 256 ^ (width w).val) (bounded : total.max.val ≤ Routes.sliceMax.val) :
    Certified ops s (layout w p live size) total 1#u32 := by
  have h := bounds
  obtain ⟨minEq, maxEq⟩ := h
  refine ⟨view.paths, by decide, ⟨by omega, bounded⟩, ?_, ?_⟩
  · intro i xs good
    simp only [layout, Encodes, Nat.zero_add] at good
    obtain ⟨_, _, _, _, _, rfl, _, rfl, _⟩ := good
    decide
  intro i range
  have zero : i = 0#u32 := by rw [UScalar.eq_equiv]; scalar_tac
  subst i
  refine ⟨total, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, ?_, scan view live ordered bounds fit⟩
  · rw [view.sizes]
    simp [Kind.size_on]
  · rw [show (0#u32).val = 0 from rfl, language]
    exact Packets.span (span live ordered true) bounds fit

/-- info: 'Anna.Counted.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certify

end Anna.Counted
