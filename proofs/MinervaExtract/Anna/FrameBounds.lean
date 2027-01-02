import Anna.Construct
import Anna.Geometry
import Anna.Limits

/-! The word describes the payload alone. The slice must also hold
    the entire header, including the complement when present. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.prefix anna.wire anna.summary
open Anna.Encodings Anna.Nodes Anna.Selectors Anna.Construct
open Anna.Limits (Checked)

namespace Anna.FrameBounds

theorem capacity (w : Word) :
    ∃ n, w.max = ok n ∧ n.val + 1 = 256 ^ (width w).val := by
  obtain ⟨read, _, pos, bound⟩ := word w
  obtain ⟨gap, sub, gv, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := 8#usize) (y := width w) bound)
  change gap.val = 8 - (width w).val at gv
  obtain ⟨bits, mul, bv⟩ := spec_imp_exists
    (UScalar.mul_spec (x := 8#usize) (y := gap) (by scalar_tac))
  change bits.val = 8 * gap.val at bv
  obtain ⟨n, shift, nv, _⟩ := spec_imp_exists
    (U64.ShiftRight_spec core.num.U64.MAX bits (by omega))
  refine ⟨n, by simp only [Word.max, read, sub, mul, shift, bind_tc_ok], ?_⟩
  rw [nv, bv, gv]
  cases w <;> decide

/-- info: 'Anna.FrameBounds.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms capacity

/-- Only the left summand has already been checked at the slice ceiling.
    A counted field may still provide an arbitrarily large upper bound. -/
theorem add_exact {a b : Size} (left : Routes.Bounded a) (right : b.min.val ≤ b.max.val) :
    Checked (a.plus b) (a.max.val + b.max.val ≤ Routes.sliceMax.val)
      (fun c => Routes.Bounded c ∧ c.min.val = a.min.val + b.min.val ∧
        c.max.val = a.max.val + b.max.val) := by
  by_cases fit : a.max.val + b.max.val ≤ Routes.sliceMax.val
  · obtain ⟨s, run, good, lo, hi, _⟩ := Routes.plus_exact a b left ⟨right, by omega⟩ fit
    exact .inl ⟨fit, s, run, good, lo, hi⟩
  obtain ⟨room, sub, val, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := Routes.sliceMax) (y := a.max) left.2)
  have no : ¬ b.max.val ≤ room.val := by omega
  unfold Routes.sliceMax at sub
  refine .inr ⟨fit, ?_⟩
  simp only [Size.plus, lift, bind_tc_ok, sub, massert, UScalar.le_equiv, no, ite_false]
  rfl

/-- info: 'Anna.FrameBounds.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_exact

structure Valid (s : Summary) : Prop where
  size : Routes.Bounded s.size
  limits : Limits.Valid s.limits

def Fits (s : Summary) (h : Length) : Prop :=
  s.size.max.val < 256 ^ (width h.word).val ∧ Limits.FitsFrame s.limits ∧
    bytes h + s.size.max.val ≤ Routes.sliceMax.val

structure WrappedBy (s : Summary) (h : Length) (out : Summary) : Prop where
  raised : Raised (bytes h) s.size out.size
  size : Routes.Bounded out.size
  limits : Limits.Framed s.limits out.limits

theorem wrap_exact {s : Summary} (input : Valid s) (h : Length) :
    Checked (s.wrap h) (Fits s h) (WrappedBy s h) := by
  obtain ⟨limit, bound, top⟩ := capacity h.word
  obtain ⟨n, read, len, _, small⟩ := header h
  have narrow : n.val ≤ Routes.sliceMax.val := by
    apply small.trans
    rw [Routes.slice_max]
    rcases System.Platform.numBits_eq with hw | hw <;> rw [hw] <;> decide
  simp only [Summary.wrap, lift, bound, bind_tc_ok, massert, UScalar.le_equiv, Geometry.widen, Fits]
  split
  · rcases Limits.frame_exact input.limits with ⟨okLimits, budget, run, cost⟩ | ⟨bad, fail⟩
    · simp only [run, read, fixed_eq narrow, bind_tc_ok]
      rcases add_exact (a := fixed n) ⟨le_rfl, narrow⟩ input.size.1 with
        ⟨fit, out, add, safe, lo, hi⟩ | ⟨tooBig, fail⟩
      · change n.val + s.size.max.val ≤ _ at fit
        change out.min.val = n.val + _ at lo
        change out.max.val = n.val + _ at hi
        rw [add]
        exact .inl ⟨⟨by omega, okLimits, by omega⟩, ⟨out, budget⟩, rfl,
          ⟨by rw [← len]; exact ⟨lo, hi⟩, safe, cost⟩⟩
      · change ¬ n.val + s.size.max.val ≤ _ at tooBig
        rw [fail]
        exact .inr ⟨by omega, rfl⟩
    · rw [fail]
      exact .inr ⟨fun yes => bad yes.2.1, rfl⟩
  · exact .inr ⟨by omega, rfl⟩

/-- info: 'Anna.FrameBounds.wrap_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrap_exact

/-- Only the stored node and its child's construction cross the boundary. -/
theorem frame_built {S : Type} {src : Source S} {s v : S} {body out : Summary}
    {d : Nat} {l : Anna.Paths.Layout} {h : Length}
    (entry : Entry src s (.Frame h v) out.size out.limits.paths)
    (child : Built src d v l body.size body.limits.paths)
    (valid : Limits.Valid body.limits) (run : body.wrap h = ok out) :
    Built src (d + 1) s (Wrapped.frame h l) out.size out.limits.paths := by
  obtain ⟨⟨fit, _⟩, raised, size, cost⟩ :=
    (wrap_exact ⟨(certify child).bounded, valid⟩ h).accepted run
  rw [cost.paths] at entry ⊢
  exact Layer.frame entry child raised size.2 fit

/-- info: 'Anna.FrameBounds.frame_built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_built

end Anna.FrameBounds
