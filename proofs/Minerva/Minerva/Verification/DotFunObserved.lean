import DotFun.Funs
import Station.Extensionality
import Minerva.Verification.Rhapsody.Context

/-! Constructive correspondence for the captured keys-loop source contact.
The complete normal result retains the literal input payload store. Native
collection/loan adequacy, translation adequacy and source-to-binary preservation
remain independent premises; this does not establish Composer callback execution
or complete frontend assignment. No new primitive or transition axiom is used. -/

open Aeneas Aeneas.Std Result ControlFlow
open minerva Station

set_option maxHeartbeats 2000000
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

namespace Minerva.Verification.DotFunObserved

abbrev Store (V : Type) := metis.dot_fun.DotFun V
abbrev Iter (V : Type) := alloc.collections.btree.map.Keys metis.dot.Dot V

/-- Exact tagged keys of the existing executable payload-map carrier. -/
def keys {V : Type} (entries : List (metis.dot.Dot × V)) : Finset (Nat × Nat) :=
  (entries.map fun entry => taggedDot entry.1).toFinset

def support {V : Type} (store : Store V) : Finset (Nat × Nat) :=
  keys store.entries.entries

/-- Every finite selected iteration has an actual normal output. This follows
the captured loop and the existing checked generated insertion call. -/
theorem loop_complete {V : Type} (entries : List (metis.dot.Dot × V))
    (before : WholeState) (canonical : WholeCanonical before) :
    ∃ observed,
      metis.dot_fun.DotFun.observed_loop ({ remaining := entries.map Prod.fst } : Iter V) before = ok observed ∧
      WholeCanonical observed ∧
      (denoteWhole observed).dots = (denoteWhole before).dots ∪ keys entries := by
  induction entries generalizing before with
  | nil =>
      refine ⟨before, ?_, canonical, ?_⟩
      · unfold metis.dot_fun.DotFun.observed_loop
        rw [loop]
        simp [metis.dot_fun.DotFun.observed_loop.body,
          alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next]
      · simp [keys]
  | cons entry rest ih =>
      rcases entry with ⟨dot, value⟩
      obtain ⟨⟨novel, middle⟩, inserted, middleCanonical, middleSupport⟩ :=
        WP.spec_imp_exists (dot_set_insert_method_spec before dot canonical)
      obtain ⟨observed, completed, observedCanonical, observedSupport⟩ := ih middle middleCanonical
      refine ⟨observed, ?_, observedCanonical, ?_⟩
      · have bodyReturned : metis.dot_fun.DotFun.observed_loop.body
            ({ remaining := ((dot, value) :: rest).map Prod.fst } : Iter V) before =
              ok (cont (({ remaining := rest.map Prod.fst } : Iter V), middle)) := by
          unfold metis.dot_fun.DotFun.observed_loop.body
          simp [alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
            inserted]
        unfold metis.dot_fun.DotFun.observed_loop
        rw [loop]
        simp only [bodyReturned, bind_tc_ok]
        exact completed
      · rw [observedSupport, middleSupport]
        ext key
        simp [keys]

/-- The actual generated observer constructs a canonical context containing
exactly every tagged key. The supplied Clone dictionary is never called. -/
theorem observed_complete {V : Type} (clone : core.clone.Clone V) (store : Store V) :
    ∃ observed,
      metis.dot_fun.DotFun.observed clone store = ok observed ∧
      WholeCanonical observed ∧ (denoteWhole observed).dots = support store := by
  let empty : WholeState := { stations := { entries := [] } }
  have canonical : WholeCanonical empty := by
    simp [empty, WholeCanonical, RowsOrdered]
  obtain ⟨observed, completed, observedCanonical, observedSupport⟩ :=
    loop_complete store.entries.entries empty canonical
  refine ⟨observed, ?_, observedCanonical, ?_⟩
  · simpa [metis.dot_fun.DotFun.observed, metis.dot_set.DotSet.new,
      alloc.collections.btree.map.BTreeMapKVGlobal.new,
      alloc.collections.btree.map.BTreeMap.keys,
      empty] using completed
  · simpa [empty, support, denoteWhole, denoteRows, pure.FrameSupport.empty] using observedSupport

/-- Constructive normal return of the actual consuming scalar selector.
The store component of the returned pair is literally the input store. -/
theorem complete (store : Store Std.U8) :
    ∃ observed,
      metis.dot_fun.dot_fun_observed_extraction_root store = ok (store, observed) ∧
      WholeCanonical observed ∧ (denoteWhole observed).dots = support store := by
  obtain ⟨observed, returned, canonical, exactSupport⟩ :=
    observed_complete core.clone.CloneU8 store
  exact ⟨observed, by simp [metis.dot_fun.dot_fun_observed_extraction_root, returned],
    canonical, exactSupport⟩

/-- A given actual returned packet also identifies its literal retained store.
Unlike complete, this corollary consumes rather than constructs a return. -/
theorem returned_store (store retained : Store Std.U8) (observed : WholeState)
    (returned : metis.dot_fun.dot_fun_observed_extraction_root store = ok (retained, observed)) :
    retained = store ∧ WholeCanonical observed ∧ (denoteWhole observed).dots = support store := by
  obtain ⟨actual, actualCall, canonical, exactSupport⟩ := complete store
  have same : (store, actual) = (retained, observed) := Result.ok.inj (actualCall.symm.trans returned)
  cases same
  exact ⟨rfl, canonical, exactSupport⟩

/-- Equal tagged keys construct the same complete canonical observed context,
while each actual returned packet retains its own payload store. -/
theorem payload_independent (left right : Store Std.U8) (sameKeys : support left = support right) :
    ∃ observed,
      metis.dot_fun.dot_fun_observed_extraction_root left = ok (left, observed) ∧
      metis.dot_fun.dot_fun_observed_extraction_root right = ok (right, observed) := by
  obtain ⟨a, leftCall, leftCanonical, leftSupport⟩ := complete left
  obtain ⟨b, rightCall, rightCanonical, rightSupport⟩ := complete right
  have same : a = b := whole_eq_of_denote_eq leftCanonical rightCanonical (by
    apply pure.FrameSupport.ext
    rw [leftSupport, rightSupport, sameKeys])
  subst b
  exact ⟨a, leftCall, rightCall⟩

/-- Exact observed support supplies the existing in-place context theorem's
coverage premise. This constructs source returns, not Composer execution. -/
theorem context_complete (store : Store Std.U8) (held : WholeState) (dot : metis.dot.Dot)
    (canonical : WholeCanonical held) (covered : support store ⊆ (denoteWhole held).dots) :
    ∃ observed projectedNovel projected deltaNovel delta merged,
      metis.dot_fun.dot_fun_observed_extraction_root store = ok (store, observed) ∧
      metis.dot_set.DotSet.insert held dot = ok (projectedNovel, projected) ∧
      metis.dot_set.DotSet.insert observed dot = ok (deltaNovel, delta) ∧
      metis.dot_set.algebra.dot_set_merge_from_extraction_root held delta = ok merged ∧
      WholeCanonical observed ∧ WholeCanonical projected ∧ WholeCanonical delta ∧
      WholeCanonical merged ∧ merged = projected := by
  obtain ⟨observed, observedCall, observedCanonical, observedSupport⟩ := complete store
  have observedCovered : (denoteWhole observed).dots ⊆ (denoteWhole held).dots := by
    simpa [observedSupport] using covered
  obtain ⟨projectedNovel, projected, deltaNovel, delta, merged, projectedCall, deltaCall,
      mergedCall, projectedCanonical, deltaCanonical, mergedCanonical, _, _, equal⟩ :=
    Rhapsody.Context.complete_inplace held observed dot canonical observedCanonical observedCovered
  exact ⟨observed, projectedNovel, projected, deltaNovel, delta, merged,
    observedCall, projectedCall, deltaCall, mergedCall, observedCanonical,
    projectedCanonical, deltaCanonical, mergedCanonical, equal⟩

end Minerva.Verification.DotFunObserved

/-- info: 'Minerva.Verification.DotFunObserved.loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObserved.loop_complete
/-- info: 'Minerva.Verification.DotFunObserved.observed_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObserved.observed_complete
/-- info: 'Minerva.Verification.DotFunObserved.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObserved.complete
/-- info: 'Minerva.Verification.DotFunObserved.returned_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObserved.returned_store
/-- info: 'Minerva.Verification.DotFunObserved.payload_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObserved.payload_independent
/-- info: 'Minerva.Verification.DotFunObserved.context_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunObserved.context_complete
