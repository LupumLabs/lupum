import MinervaOrder.PetriRealization
import MinervaOrder.SpineCompletionProbe

/-!
# Ordinary resource nets with bounded silent evaluation

The certificate applies to every reachable marking, including stale-cache
phases. Logical labels and administrative transitions occupy separate cases.
-/

namespace MinervaOrder.PetriNet

open Spine

variable {P T S A Q : Type*}

structure EvaluationCertificate (N : Net P T) (source : LTS S A) (initial : S) where
  label : T → Option A
  evaluation : Evaluation ((ReachableMarking.system N).relabel label) source
  initial_eq : evaluation.decode (ReachableMarking.start N) = initial

namespace ResourceCertificate

variable {N : Net P T} {source : LTS S A} {initial : S}

def asEvaluation (C : ResourceCertificate N source initial) :
    EvaluationCertificate N source initial where
  label t := some (C.label t)
  evaluation := {
    decode := C.decode
    delay := 0
    remaining _ := 0
    bounded _ := le_rfl
    silent := by rintro m m' ⟨t, _, impossible⟩; cases impossible
    visible := by
      rintro m a m' ⟨t, step, ha⟩
      obtain rfl := Option.some.inj ha
      obtain ⟨h, rfl⟩ := (ReachableMarking.step_iff _ _ _).mp step
      exact C.sound m t h
    progress := by intro m h; exact False.elim (Nat.lt_irrefl _ h)
    ready := by
      intro m _ a s step
      obtain ⟨t, h, ht, hs⟩ := C.complete m a s step
      exact ⟨m.advance t h, ⟨t, ⟨h, rfl⟩, congrArg some ht⟩, hs⟩ }
  initial_eq := C.initial_eq

end ResourceCertificate

namespace EvaluationCertificate

variable {N : Net P T} {source : LTS S A} {initial : S}

def observe (C : EvaluationCertificate N source initial) (z : ReachableMarking N × Q) : S × Q :=
  (C.evaluation.decode z.1, z.2)

theorem observed_initial (C : EvaluationCertificate N source initial) (q : Q) :
    C.observe (ReachableMarking.start N, q) = (initial, q) :=
  Prod.ext C.initial_eq rfl

theorem observed_bisimulation (C : EvaluationCertificate N source initial)
    (update : Q → S → A → S → Q) :
    DivergencePreservingBisimulation (C.evaluation.observed update)
      ((source.withMonitor update).relabel some) none (fun z s => C.observe z = s) :=
  (C.evaluation.withMonitor update).explicit_divergence

theorem full_completion_probes (C : EvaluationCertificate N source initial)
    (update : Q → S → A → S → Q) :
    DivergencePreservingBisimulation
      ((C.evaluation.observed update).silentCompletionProbe C.observe)
      (((source.withMonitor update).completionProbe id).relabel some) none
      (fun z s => z.map C.observe = s) :=
  (C.evaluation.withMonitor update).completion_probe_bisimulation id

end EvaluationCertificate

end MinervaOrder.PetriNet

/-- info: 'MinervaOrder.PetriNet.EvaluationCertificate.observed_initial' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EvaluationCertificate.observed_initial

/-- info: 'MinervaOrder.PetriNet.EvaluationCertificate.observed_bisimulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EvaluationCertificate.observed_bisimulation

/-- info: 'MinervaOrder.PetriNet.EvaluationCertificate.full_completion_probes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EvaluationCertificate.full_completion_probes

/-- info: 'MinervaOrder.PetriNet.ResourceCertificate.asEvaluation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ResourceCertificate.asEvaluation
