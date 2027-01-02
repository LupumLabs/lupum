import Anna.Choices

/-! A tag is never deferred. An empty input can still complete because
    the selected child has a witness inside the projected budget. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open core.result.Result.Insts
open anna.wire anna.paths anna.prefix
open Anna.Paths Anna.Nodes Anna.Search Anna.Records Anna.Budgets
open Anna.Selectors Anna.Branches Anna.Choices

namespace Anna.Tags

private theorem span {tag : Std.U8} {a : Language} {s total : Size}
    (full : Spans a s) (raised : Raised 1 s total) : Spans (Tagged tag a) total := by
  obtain ⟨lo, hi⟩ := raised
  have order := full.1
  refine ⟨by omega, ?_⟩
  intro n
  constructor
  · intro fits
    unfold Contains at fits
    obtain ⟨ys, good, len⟩ := (full.2 (n-1)).mp (by unfold Contains; omega)
    exact ⟨_, ⟨ys, rfl, good⟩, by rw [List.length_cons]; omega⟩
  · rintro ⟨_, ⟨ys, rfl, good⟩, rfl⟩
    have inside := (full.2 _).mpr ⟨ys, good, rfl⟩
    rw [List.length_cons]
    unfold Contains at *
    omega

private theorem tagged {tag : Std.U8} {input : Slice Std.U8} {budget room : Size}
    {a : Language} {r : Read} {out : Result Read}
    (literal : Reads (fun xs => xs = [tag]) input.val r)
    (exists_ : ∃ xs, Restrict a room xs)
    (trim : ∀ n, Contains room n ↔ Contains budget (1 + n))
    (stop : ∀ e, r = .Err e → out = ok (.Err e))
    (child : ∀ k, r = .Ok k → ∀ sub, Packets.Suffix input 1#usize = ok sub →
        ∃ next, Reads (Restrict a room) sub.val next ∧ Moved 1#usize out next) :
    ∃ result, out = ok result ∧ Reads (Restrict (Tagged tag a) budget) input.val result := by
  have agree (ys : Bytes) : Restrict (Tagged tag a) budget ([tag] ++ ys) ↔ Restrict a room ys := by
    simp [Restrict, Tagged, trim, Nat.add_comm]
  cases r with
  | Ok k =>
    obtain ⟨_, rfl, pre, _⟩ := literal
    obtain ⟨sub, get, val⟩ := remaining input 1#usize pre.length_le
    obtain ⟨result, good, done⟩ := child k rfl sub get
    have split : input.val = [tag] ++ sub.val := by
      obtain ⟨ys, eq⟩ := pre
      rw [val, ← eq]
      rfl
    apply after_head split rfl _ agree good done
    rintro _ ⟨⟨ys, rfl, _⟩, _⟩
    simp
  | Err e =>
    refine ⟨.Err e, stop e rfl, ?_⟩
    cases e with
    | Cut =>
      obtain ⟨_, rfl, pre, short⟩ := literal
      obtain ⟨ys, good⟩ := exists_
      exact ⟨_, (agree _).mpr good, pre.trans (List.prefix_append _ _),
        short.trans_le (List.prefix_append _ ys).length_le⟩
    | Foreign =>
      constructor
      · rintro ⟨_, ⟨⟨ys, rfl, _⟩, _⟩, pre⟩
        rcases comparable pre (List.prefix_append [tag] ys) with left | right
        · exact literal.1 ⟨_, rfl, left⟩
        · exact literal.2 ⟨_, rfl, right⟩
      · rintro ⟨_, ⟨⟨ys, rfl, _⟩, _⟩, pre⟩
        exact literal.2 ⟨_, rfl, (List.prefix_append _ ys).trans pre⟩

private theorem read {S : Type} {ops : Scan S} {s v : S} {xs : Slice (Std.U8 × S)}
    {tag : Std.U8} {count p d : Std.U32} {l outer : Layout} {total size path : Size}
    (view : View ops s (.Tagged xs) total count)
    (found : branch ops xs p = ok (.Ok (tag, v, d)))
    (same : ∀ pass, Encodes outer (checks pass) p.val = Tagged tag (Encodes l (checks pass) d.val))
    (full : Spans (Encodes l true d.val) size) (scan : Scans ops v l d size)
    (raised : Raised 1 size path) : Scans ops s outer p path := by
  intro pass budget input low ord high
  obtain ⟨room, remove, lo, order, hi, trim⟩ := narrow (n := 1#usize) raised low ord high
  have possible := (pass_spans pass full).2 room.min.val
  obtain ⟨ys, written, length⟩ := possible.mp ⟨lo, order.trans hi⟩
  let literal := Array.to_slice (Array.make 1#usize [tag])
  obtain ⟨r, call, good⟩ := Prefixes.literal_read literal input
  rw [view.read, same pass]
  refine tagged (tag := tag) good ⟨ys, written, by rw [length]; exact ⟨le_rfl, order⟩⟩ trim ?_ ?_
  · rintro e rfl
    unfold literal at call
    simp only [Kind.scan, found, bind_tc_ok, CoreOpsTry.branch, lift]
    conv => lhs; whnf
    simp only [call, bind_tc_ok, CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  · rintro k rfl sub get
    obtain ⟨next, run, valid⟩ := scan pass room sub lo order hi
    refine ⟨next, valid, ?_⟩
    unfold literal at call
    unfold Packets.Suffix at get
    cases next <;> simp only [Moved, Kind.scan, found, bind_tc_ok, CoreOpsTry.branch, lift]
    all_goals
      conv => lhs; whnf
      simp only [call, remove, get, run, bind_tc_ok,
        CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

/-- The selected block is shared by the size computation and the tag
    test, including when a single cached path bypasses the size loop. -/
theorem certify {S : Type} {ops : Scan S} {s : S} {xs : Slice (Std.U8 × S)}
    {child : Label} {ns : List Std.U32} {count : Std.U32} {total : Size}
    (view : View ops s (.Tagged xs) total count)
    (family : Family (Certified ops) xs.val child ns total count) :
    Certified ops s (layout (tags xs.val) ns child) total count := by
  refine ⟨view.paths, family.positive, family.bounded, complete family, ?_⟩
  intro p bound
  obtain ⟨answer, _, miss, hit⟩ := Routes.branch_exact ns p
  rw [family.sum] at bound
  rcases answer with _ | ⟨i, d⟩
  · exact (bound.not_ge (miss.mp rfl)).elim
  obtain ⟨n, at_, digit, index⟩ := (hit i d).mp rfl
  obtain ⟨small, eq⟩ := List.getElem?_eq_some_iff.mp at_
  have ix : i < xs.val.length := by rw [family.cases.length_eq]; exact small
  obtain ⟨tag, v, item⟩ : ∃ tag v, xs.val[i]? = some (tag, v) :=
    ⟨xs.val[i].1, xs.val[i].2, List.getElem?_eq_getElem ix⟩
  have pair : xs.val[i] = (tag, v) := Option.some.inj ((List.getElem?_eq_getElem ix).symm.trans item)
  have data := family.cases.get ix small
  change Case (Certified ops) child total count xs.val[i] ns[i] at data
  rw [pair, eq] at data
  obtain ⟨size, valid, lower, upper, cache⟩ := data
  have found := Branches.found (counts family) item at_ digit index
  obtain ⟨body, get, ⟨lo, hi, one⟩, full, scan⟩ := valid.path d digit
  obtain ⟨ord, bounded⟩ := family.bounded
  obtain ⟨path, fw, plus, minEq, maxEq⟩ :=
    Wrapped.prepend 1#usize body full.1 (show 1 + body.max.val ≤ Routes.sliceMax.val by omega)
  change path.min.val = 1 + body.min.val at minEq
  change path.max.val = 1 + body.max.val at maxEq
  have single : count.val = 1 → path = total := by
    intro singleton
    have first := inside at_
    have sum := family.sum
    have unique : n.val = 1 := by omega
    obtain ⟨l, u⟩ := cache singleton
    rw [one unique] at minEq maxEq
    exact interval_eq (by omega) (by omega)
  have computed : ops.size_on s p = ok (.Ok path) := by
    rw [view.sizes]
    by_cases onlyOne : count = 1#u32
    · rw [single (by rw [onlyOne]; rfl)]
      simp only [Kind.size_on, onlyOne, ite_true]
    · simp only [Kind.size_on, onlyOne, ite_false, found, CoreOpsTry.branch, bind_tc_ok]
      conv => lhs; whnf
      simp only [fw, get, plus, bind_tc_ok]
  refine ⟨path, computed, ⟨by omega, by omega, single⟩, ?_, ?_⟩
  · rw [language family item at_ digit index]
    exact span full ⟨minEq, maxEq⟩
  · exact read view found (fun pass => language family item at_ digit index (checks pass))
      full scan ⟨minEq, maxEq⟩

/-- info: 'Anna.Tags.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certify

end Anna.Tags
