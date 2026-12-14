import Intuitif.Funs
import Intuit.Memory

/-! Complete bounded admission of the exact caller header and profile storage. -/

namespace Minerva.Verification.Intuitif.Admission

open Aeneas Aeneas.Std Result WP intuitif_capture

def HeaderValid (worlds atoms profiles : Std.Usize) (probe : intuitif.catalog.Probe) : Prop :=
  probe.source.val < worlds.val ∧ probe.offset.val + atoms.val ≤ profiles.val

def Headers (probes : Slice intuitif.catalog.Probe) (worlds atoms profiles : Std.Usize) : Prop :=
  ∀ index : Fin probes.val.length, HeaderValid worlds atoms profiles probes.val[index.val]

def Valid (catalog : intuitif.catalog.Catalog) : Prop :=
  Headers catalog.probes catalog.subject.query.model.frame.worlds catalog.subject.query.model.atoms
    (Slice.len catalog.profiles)

def Ready (subject : intuit.frontier.FrontierQuery) (probes : Slice intuitif.catalog.Probe)
    (profiles : Slice Bool) (limits : intuitif.catalog.CatalogLimits) : Prop :=
  probes.val.length ≤ limits.probes.val ∧ probes.val.length ≤ limits.work.val ∧
    Headers probes subject.query.model.frame.worlds subject.query.model.atoms (Slice.len profiles)

theorem headers_run (probes : Slice intuitif.catalog.Probe) (worlds atoms profiles : Std.Usize) :
    ∃ result, intuitif.catalog.validate_headers probes worlds atoms profiles = ok result ∧
      (result = .Ok () ↔ Headers probes worlds atoms profiles) := by
  unfold intuitif.catalog.validate_headers intuitif.catalog.validate_headers_loop
  let inv := fun index : Std.Usize => index.val ≤ probes.val.length ∧
    ∀ idx : Fin probes.val.length, idx.val < index.val →
      HeaderValid worlds atoms profiles probes.val[idx.val]
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun index => probes.val.length - index.val)
  · intro index state
    obtain ⟨bound, prior⟩ := state
    rw [intuitif.catalog.validate_headers_loop.body]
    by_cases inside : index.val < probes.val.length
    · have test : index < Slice.len probes := by simpa using inside
      simp only [test, ite_true]
      obtain ⟨probe, indexed, entry⟩ := spec_imp_exists (Slice.index_usize_spec probes index inside)
      rw [indexed]
      simp only [bind_tc_ok]
      by_cases outside : probe.source ≥ worlds
      · simp only [outside, ite_true, spec_ok]
        constructor
        · intro h; cases h
        · intro all
          have one := all ⟨index.val, inside⟩
          rw [← entry] at one
          have : worlds.val ≤ probe.source.val := outside
          exact False.elim (by unfold HeaderValid at one; omega)
      · simp only [outside, ite_false]
        have addition := Usize.checked_add_bv_spec probe.offset atoms
        cases checked : Usize.checked_add probe.offset atoms with
        | none =>
          simp only [checked] at addition
          simp only [lift, bind_tc_ok, spec_ok]
          constructor
          · intro h; cases h
          · intro all
            have one := all ⟨index.val, inside⟩
            rw [← entry] at one
            exact False.elim (by unfold HeaderValid at one; scalar_tac)
        | some stop =>
          simp only [checked] at addition
          simp only [lift, bind_tc_ok]
          by_cases tooLong : stop > profiles
          · simp only [tooLong, ite_true, spec_ok]
            constructor
            · intro h; cases h
            · intro all
              have one := all ⟨index.val, inside⟩
              rw [← entry] at one
              exact False.elim (by unfold HeaderValid at one; scalar_tac)
          · simp only [tooLong, ite_false]
            obtain ⟨next, incremented, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := index) (y := 1#usize)
                (by have := Slice.length_ineq probes; scalar_tac))
            rw [incremented]
            simp only [bind_tc_ok, spec_ok]
            have nextEq : next.val = index.val + 1 := by simpa using nextValue
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro idx earlier
            by_cases previous : idx.val < index.val
            · exact prior idx previous
            · have same : idx.val = index.val := by omega
              have good : HeaderValid worlds atoms profiles probe := by
                unfold HeaderValid
                constructor <;> scalar_tac
              simpa only [entry, ← same] using good
    · have test : ¬ index < Slice.len probes := by simpa using inside
      simp only [test, ite_false, spec_ok]
      exact ⟨fun _ idx => prior idx (by omega), fun _ => trivial⟩
  · exact ⟨by simp, by simp⟩

theorem run (subject : intuit.frontier.FrontierQuery) (probes : Slice intuitif.catalog.Probe)
    (profiles : Slice Bool) (limits : intuitif.catalog.CatalogLimits) :
    ∃ result, intuitif_capture.catalog subject probes profiles limits = ok result ∧
      match result with
      | .Err _ => ¬ Ready subject probes profiles limits
      | .Ok catalog => catalog = ⟨subject, probes, profiles⟩ ∧
          Ready subject probes profiles limits ∧ Valid catalog := by
  simp only [intuitif_capture.catalog, intuitif.catalog.Catalog.new]
  by_cases count : Slice.len probes > limits.probes
  · simp only [count, ite_true]
    refine ⟨_, rfl, ?_⟩
    intro h
    have := h.1
    scalar_tac
  · simp only [count, ite_false]
    by_cases work : Slice.len probes > limits.work
    · simp only [work, ite_true]
      refine ⟨_, rfl, ?_⟩
      intro h
      have := h.2.1
      scalar_tac
    · simp only [work, ite_false, intuit.frontier.FrontierQuery.impl.query,
        intuit.query.Query.impl.model, intuit.model.Model.impl.frame,
        intuit.frame.Frame.impl.worlds, intuit.model.Model.impl.atoms, bind_tc_ok]
      obtain ⟨result, executed, checked⟩ := headers_run probes
        subject.query.model.frame.worlds subject.query.model.atoms (Slice.len profiles)
      rw [executed]
      simp only [bind_tc_ok]
      cases result with
      | Err error =>
        refine ⟨_, rfl, ?_⟩
        intro h
        have impossible := checked.mpr h.2.2
        cases impossible
      | Ok value =>
        cases value
        have all := checked.mp rfl
        exact ⟨_, rfl, rfl, ⟨by scalar_tac, by scalar_tac, all⟩, all⟩

theorem too_many (subject : intuit.frontier.FrontierQuery) (probes : Slice intuitif.catalog.Probe)
    (profiles : Slice Bool) (limits : intuitif.catalog.CatalogLimits)
    (count : limits.probes.val < probes.val.length) :
    intuitif_capture.catalog subject probes profiles limits =
      ok (.Err (.ProbeLimit (Slice.len probes) limits.probes)) := by
  have failed : Slice.len probes > limits.probes := by simpa using count
  simp only [intuitif_capture.catalog, intuitif.catalog.Catalog.new, failed, ite_true]

theorem insufficient_admission (subject : intuit.frontier.FrontierQuery)
    (probes : Slice intuitif.catalog.Probe) (profiles : Slice Bool)
    (limits : intuitif.catalog.CatalogLimits)
    (count : probes.val.length ≤ limits.probes.val) (work : limits.work.val < probes.val.length) :
    intuitif_capture.catalog subject probes profiles limits =
      ok (.Err (.Refused (.Budget .Work))) := by
  have allowed : ¬ Slice.len probes > limits.probes := by simpa using Nat.not_lt.mpr count
  have failed : Slice.len probes > limits.work := by simpa using work
  simp only [intuitif_capture.catalog, intuitif.catalog.Catalog.new, allowed, failed,
    ite_false, ite_true]

end Minerva.Verification.Intuitif.Admission

/-- info: 'Minerva.Verification.Intuitif.Admission.HeaderValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Admission.HeaderValid

/-- info: 'Minerva.Verification.Intuitif.Admission.Headers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Admission.Headers

/-- info: 'Minerva.Verification.Intuitif.Admission.Valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Admission.Valid

/-- info: 'Minerva.Verification.Intuitif.Admission.Ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Admission.Ready

/-- info: 'Minerva.Verification.Intuitif.Admission.headers_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Admission.headers_run

/-- info: 'Minerva.Verification.Intuitif.Admission.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Admission.run

/-- info: 'Minerva.Verification.Intuitif.Admission.too_many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Admission.too_many

/-- info: 'Minerva.Verification.Intuitif.Admission.insufficient_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Admission.insufficient_admission
