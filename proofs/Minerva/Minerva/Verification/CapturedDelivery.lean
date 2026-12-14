import DotFun.DeliveryU8.Funs
import DotFun.DeliveryBool.Funs
import Minerva.Verification.EffectTransport

/-! The generated Rust callers, including concrete dispatch and receiver
writeback. The schedule and the schema map are Lean operations. -/

open Aeneas Aeneas.Std Result minerva
open minerva.metis.dot_fun.store.ExcludedTraitImpl_0

noncomputable section

namespace Minerva.Verification.CapturedDelivery

open EffectTransport DotFunCausalMerge

variable {V : Type}

abbrev Dotted (V : Type) := metis.causal_store.pair.Dotted (Store V)

def pack (s : Frame V) : Dotted V := ⟨s.1, s.2⟩

abbrev bytes := DeliveryU8.metis.causal_store.pair.deliver_u8
abbrev flags := DeliveryBool.metis.causal_store.pair.deliver_bool

/-- Equality of the complete result, including modeled failure and divergence.
No coverage, canonicality or successful return is assumed. -/
theorem bytes_exact (s m : Frame Std.U8) :
    bytes (pack s) (pack m) = (do let t ← deliver core.clone.CloneU8 s m; ok (pack t)) := by
  unfold bytes DeliveryU8.metis.causal_store.pair.deliver_u8
    DeliveryU8.metis.causal_store.pair.Dotted.merge_from
    DeliveryU8.metis.dot_fun.DotFun.Insts.MinervaMetisCausal_storeStoreDotStore.causal_merge_from
    deliver metis.dot_set.algebra.dot_set_merge_from_extraction_root
  simp only [pack]
  cases causal_merge_from core.clone.CloneU8 s.1 s.2 m.1 m.2 <;>
    cases metis.dot_set.algebra.DotSet.merge_from s.2 m.2 <;> rfl

theorem flags_exact (s m : Frame Bool) :
    flags (pack s) (pack m) = (do let t ← deliver core.clone.CloneBool s m; ok (pack t)) := by
  unfold flags DeliveryBool.metis.causal_store.pair.deliver_bool
    DeliveryBool.metis.causal_store.pair.Dotted.merge_from
    DeliveryBool.metis.dot_fun.DotFun.Insts.MinervaMetisCausal_storeStoreDotStore.causal_merge_from
    deliver metis.dot_set.algebra.dot_set_merge_from_extraction_root
  simp only [pack]
  cases causal_merge_from core.clone.CloneBool s.1 s.2 m.1 m.2 <;>
    cases metis.dot_set.algebra.DotSet.merge_from s.2 m.2 <;> rfl

/-- Feed each returned receiver directly into the next generated call. -/
def run (call : Dotted V → Dotted V → Result (Dotted V)) (s : Dotted V) :
    List (Dotted V) → Result (List (Dotted V))
  | [] => ok []
  | m :: rest => do
    let next ← call s m
    let tail ← run call next rest
    ok (next :: tail)

private theorem run_exact (call : Dotted V → Dotted V → Result (Dotted V))
    (clone : core.clone.Clone V)
    (step : ∀ s m, call (pack s) (pack m) = (do let t ← deliver clone s m; ok (pack t)))
    (s : Frame V) (ms : List (Frame V)) :
    run call (pack s) (ms.map pack) = (do let ts ← trace clone s ms; ok (ts.map pack)) := by
  induction ms generalizing s with
  | nil => rfl
  | cons m rest ih =>
    rw [List.map_cons, run, step, trace]
    cases deliver clone s m with
    | ok next =>
      simp only [bind_tc_ok, ih]
      cases trace clone next rest <;> rfl
    | _ => rfl

theorem bytes_run (s : Frame Std.U8) (ms : List (Frame Std.U8)) :
    run bytes (pack s) (ms.map pack) =
      (do let ts ← trace core.clone.CloneU8 s ms; ok (ts.map pack)) :=
  run_exact bytes _ bytes_exact s ms

theorem flags_run (s : Frame Bool) (ms : List (Frame Bool)) :
    run flags (pack s) (ms.map pack) =
      (do let ts ← trace core.clone.CloneBool s ms; ok (ts.map pack)) :=
  run_exact flags _ flags_exact s ms

/-- Both actual monomorphizations agree at every cut after projection. -/
theorem transport (f : Dot → Std.U8 → Bool) {s : Frame Std.U8} (hs : Valid s)
    (ms : List (Frame Std.U8)) (valid : ∀ m ∈ ms, Valid m) :
    ∃ frames : List (Frame Std.U8), run bytes (pack s) (ms.map pack) = ok (frames.map pack) ∧
      run flags (pack (project f s)) ((ms.map (project f)).map pack) =
        ok ((frames.map (project f)).map pack) := by
  obtain ⟨frames, left, right⟩ := trace_square core.clone.CloneU8 core.clone.CloneBool
    (fun _ => rfl) (fun _ => rfl) f hs ms valid
  exact ⟨frames, by rw [bytes_run, left]; rfl, by rw [flags_run, right]; rfl⟩

end Minerva.Verification.CapturedDelivery

/-- info: 'Minerva.Verification.CapturedDelivery.bytes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CapturedDelivery.bytes_exact

/-- info: 'Minerva.Verification.CapturedDelivery.flags_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CapturedDelivery.flags_exact

/-- info: 'Minerva.Verification.CapturedDelivery.bytes_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CapturedDelivery.bytes_run

/-- info: 'Minerva.Verification.CapturedDelivery.flags_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CapturedDelivery.flags_run

/-- info: 'Minerva.Verification.CapturedDelivery.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CapturedDelivery.transport
