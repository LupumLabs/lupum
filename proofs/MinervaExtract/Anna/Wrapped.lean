import Anna.Packets

/-! A frame restricts its child's existing path to one payload length.
    Neither an ordinary header nor a complemented one adds another path. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open core.result.Result.Insts
open anna.wire anna.paths anna.prefix
open Anna.Paths Anna.Nodes Anna.Encodings Anna.Headers Anna.Search
open Anna.Records Anna.Budgets Anna.Selectors Anna.Packets

namespace Anna.Wrapped

def frame (h : Length) (l : Layout) : Layout :=
  .select (bytes h) (fun head => Header h head (declared h head))
    (fun head => .limit (fun n => n = declared h head) l) (fun _ => 0)

theorem language (h : Length) (l : Layout) (v : Bool) (p : Nat) :
    Encodes (frame h l) v p = Enclosed h (Encodes l v p) := by
  funext xs
  apply propext
  simp only [frame, Encodes, Nat.zero_add]
  constructor
  · rintro ⟨head, body, i, _, valid, rfl, rfl, size, good⟩
    exact ⟨head, body, rfl, size.symm ▸ valid, good⟩
  · rintro ⟨head, body, rfl, valid, good⟩
    obtain ⟨len, size⟩ := known valid
    exact ⟨head, body, p, len, size.symm ▸ valid, rfl, rfl, size.symm, good⟩

/-- info: 'Anna.Wrapped.language' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms language

theorem prepend (n : Std.Usize) (s : Size) (ord : s.min.val ≤ s.max.val)
    (fit : n.val + s.max.val ≤ Routes.sliceMax.val) :
    ∃ total, Size.fixed n = ok (fixed n) ∧ (fixed n).plus s = ok total ∧
      Raised n.val s total := by
  obtain ⟨t, run, _, lo, hi, _⟩ := Routes.plus_exact (fixed n) s
    ⟨le_rfl, show n.val ≤ Routes.sliceMax.val by omega⟩ ⟨ord, by omega⟩ fit
  exact ⟨t, fixed_eq (by omega), run, lo, hi⟩

/-- info: 'Anna.Wrapped.prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prepend

private theorem wrapped_read {S : Type} {ops : Scan S} {h : Length} {s v : S} {l : Layout}
    {count p : Std.U32} {total inside path : Size}
    (view : View ops s (.Frame h v) total count) (span : Spans (Encodes l true p.val) inside)
    (scan : Scans ops v l p inside) (raised : Raised (bytes h) inside path)
    (fit : inside.max.val < 256 ^ (width h.word).val)
    (bounded : inside.max.val ≤ Routes.sliceMax.val) :
    Scans ops s (frame h l) p path := by
  intro pass budget input low ord high
  obtain ⟨n, widthRun, val, _⟩ := header h
  rw [← val] at raised
  obtain ⟨room, remove, lo, order, hi, trim⟩ := narrow raised low ord high
  rw [view.read, language]
  change ∃ r, _ ∧ Reads (Restrict (Enclosed h (Encodes l (checks pass) p.val)) budget) input.val r
  apply Packets.scan val (pass_spans pass span) lo order hi fit trim
  · intro e fail
    simp only [Kind.scan, widthRun, remove, fail, bind_tc_ok, CoreOpsTry.branch,
      CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  · intro k read good sub get
    have sized := fixed_eq (good.2.trans (hi.trans bounded))
    obtain ⟨r, run, valid⟩ := scan pass (fixed k) sub (lo.trans good.1) le_rfl (good.2.trans hi)
    refine ⟨r, valid, ?_⟩
    unfold Suffix at get
    cases r <;> simp only [Moved, Kind.scan, widthRun, remove, read, bind_tc_ok, CoreOpsTry.branch,
      sized, get, run, CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

/-- No assumption about the parent's search, path sizes or reads.
    The cached total is the child's declared interval plus the header. -/
theorem certify {S : Type} {ops : Scan S} {h : Length} {s v : S} {l : Layout}
    {count : Std.U32} {total body : Size}
    (view : View ops s (.Frame h v) total count) (child : Certified ops v l body count)
    (bounds : Raised (bytes h) body total) (bounded : total.max.val ≤ Routes.sliceMax.val)
    (fit : body.max.val < 256 ^ (width h.word).val) :
    Certified ops s (frame h l) total count := by
  obtain ⟨minEq, maxEq⟩ := bounds
  have order := child.bounded.1
  refine ⟨view.paths, child.positive, ⟨by omega, bounded⟩, ?_, ?_⟩
  · intro p xs good
    rw [language] at good
    obtain ⟨_, ys, _, _, valid⟩ := good
    exact child.complete p ys valid
  intro p range
  obtain ⟨inside, get, restrict, spans, scan⟩ := child.path p range
  obtain ⟨n, widthRun, val, _⟩ := header h
  obtain ⟨low, high, singleton⟩ := restrict
  obtain ⟨path, fw, plus, raised⟩ := prepend n inside spans.1 (by omega)
  rw [val] at raised
  obtain ⟨minPath, maxPath⟩ := raised
  have cached : count.val = 1 → path = total := by
    intro one
    obtain rfl := singleton one
    exact interval_eq (by omega) (by omega)
  have dispatch : ops.size_on s p = ok (.Ok path) := by
    rw [view.sizes]
    by_cases one : count = 1#u32
    · rw [cached (by rw [one]; rfl)]
      simp only [Kind.size_on, one, ite_true]
    · simp only [Kind.size_on, one, ite_false, widthRun, fw, get, plus, bind_tc_ok, CoreOpsTry.branch]
  refine ⟨path, dispatch, ⟨by omega, by omega, cached⟩, ?_, ?_⟩
  · rw [language]
    exact Packets.span spans ⟨minPath, maxPath⟩ (high.trans_lt fit)
  · exact wrapped_read view spans scan ⟨minPath, maxPath⟩ (high.trans_lt fit)
      (high.trans child.bounded.2)

/-- info: 'Anna.Wrapped.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certify

end Anna.Wrapped
