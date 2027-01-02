import Anna.Classes
import Anna.Utf8

/-! A counted payload either constrains each byte independently or
    requires whole UTF-8 scalars in the declared number of bytes. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.classes anna.wire Anna.Classes

namespace Anna.Payloads

def Every (a : Class) (xs : List Std.U8) : Prop := ∀ b ∈ xs, Allows a b

def Accepts : Payload → List Std.U8 → Prop
  | .Run a => Every a
  | .Utf8 => Utf8.Text

def Live : Payload → Prop
  | .Run a => ∃ b, Allows a b
  | .Utf8 => True

theorem inhabited {p : Payload} (live : Live p) (n : Nat) :
    ∃ xs, xs.length = n ∧ Accepts p xs := by
  cases p with
  | Run a =>
    obtain ⟨b, h⟩ := live
    refine ⟨List.replicate n b, List.length_replicate, ?_⟩
    intro c mem
    rwa [(List.mem_replicate.mp mem).2]
  | Utf8 => exact Utf8.complete .Ready n (Nat.zero_le n)

/-- info: 'Anna.Payloads.inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inhabited

theorem all_bytes (a : Class) (xs : Slice Std.U8) :
    ∃ yes, all_in a xs = ok yes ∧ (yes = true ↔ Every a xs.val) := by
  let inv := fun i : Std.Usize => i.val ≤ xs.val.length ∧ Every a (xs.val.take i.val)
  suffices result : all_in a xs ⦃ yes => yes = true ↔ Every a xs.val ⦄
      from spec_imp_exists result
  unfold all_in all_in_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => xs.val.length - i.val)
  · rintro i ⟨le, seen⟩
    simp only [all_in_loop.body]
    by_cases more : i < xs.len
    · have lt : i.val < xs.val.length := by simpa using more
      obtain ⟨b, read, value⟩ := spec_imp_exists (xs.index_usize_spec i lt)
      obtain ⟨found, call, test⟩ := allows a b
      simp only [more, ite_true, read, call, bind_tc_ok]
      cases verdict : found with
      | true =>
        obtain ⟨n, add, size⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have next : n.val = i.val + 1 := by simpa using size
        simp only [ite_true, add, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [next, List.take_succ_eq_append_getElem lt, ← value]
        intro c mem
        rcases List.mem_append.mp mem with old | last
        · exact seen c old
        · obtain rfl := List.mem_singleton.mp last
          exact test.mp verdict
      | false =>
        simp only [Bool.false_eq_true, ite_false, spec_ok, false_iff]
        intro all
        have valid := all b (by rw [value]; exact List.getElem_mem lt)
        exact Bool.false_ne_true (verdict.symm.trans (test.mpr valid))
    · have ge : xs.val.length ≤ i.val := by simpa using more
      rw [List.take_of_length_le ge] at seen
      simp only [more, ite_false, spec_ok, true_iff]
      exact seen
  · simp [inv, Every]

/-- info: 'Anna.Payloads.all_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_bytes

private theorem ascii (xs : Slice Std.U8) :
    ∃ n, anna.utf8.ascii_prefix xs = ok n ∧ (n = xs.len ↔ Every (.Range 0#u8 127#u8) xs.val) := by
  obtain ⟨n, call, le, seen, partial_⟩ := Ascii.prefix_safe xs
  refine ⟨n, call, ?_⟩
  rw [UScalar.eq_equiv]
  change n.val = xs.val.length ↔ _
  constructor
  · intro eq
    rw [eq, List.take_length] at seen
    intro b mem
    have lt := seen b mem
    simp [Allows]
    omega
  · intro all
    by_contra ne
    apply (partial_ (by omega)).2
    intro b mem
    have h := all b (List.mem_of_mem_drop (List.mem_of_mem_take mem))
    simp [Allows] at h
    omega

private theorem run (a : Class) (xs : Slice Std.U8) (n : Std.Usize) :
    ∃ yes, Payload.accepts (.Run a) xs n = ok yes ∧ (yes = true ↔ Every a xs.val) := by
  cases a with
  | Range lo hi =>
    simp only [Payload.accepts]
    split
    · split
      · refine ⟨true, rfl, iff_of_true rfl ?_⟩
        intro b _
        change 0 ≤ b.val ∧ b.val ≤ 255
        scalar_tac
      · obtain ⟨k, call, eq⟩ := ascii xs
        simp only [call, bind_tc_ok]
        exact ⟨_, rfl, by rw [decide_eq_true_eq]; exact eq⟩
      · exact all_bytes _ _
    · exact all_bytes _ _
  | Mask _ | Set _ | Plain => exact all_bytes _ _

/-- The constructor requires an inhabited alphabet. Thus every byte
    still missing can be filled, subject only to scalar completion. -/
theorem exact_room (p : Payload) (live : Live p) (xs : Slice Std.U8) (length : Std.Usize)
    (le : xs.val.length ≤ length.val) :
    ∃ yes, p.accepts xs length = ok yes ∧ (yes = true ↔
      ∃ ys, ys.length = length.val - xs.val.length ∧ Accepts p (xs.val ++ ys)) := by
  cases p with
  | Utf8 =>
    obtain ⟨room, sub, val, _⟩ := spec_imp_exists
      (UScalar.sub_spec (x := length) (y := xs.len) (by simpa using le))
    obtain ⟨yes, call, eq⟩ := Utf8.accepts_exact xs room
    refine ⟨yes, by simp only [Payload.accepts, sub, bind_tc_ok, call], ?_⟩
    simpa [Accepts, val] using eq
  | Run a =>
    obtain ⟨yes, call, eq⟩ := run a xs length
    refine ⟨yes, call, eq.trans ?_⟩
    constructor
    · intro seen
      obtain ⟨ys, len, full⟩ := inhabited live (length.val - xs.val.length)
      refine ⟨ys, len, ?_⟩
      intro b mem
      exact (List.mem_append.mp mem).elim (seen b) (full b)
    · rintro ⟨ys, _, valid⟩ b mem
      exact valid b (List.mem_append_left _ mem)

/-- info: 'Anna.Payloads.exact_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_room

end Anna.Payloads
