import Vav.NativeContact.Artifact

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Minerva.Verification.VavNativeContact

open Vav.NativeContact

-- These are source-origin paths, not native executions.
theorem production_accepted : check production = true := by decide

theorem production_contacts : HandoffShape production :=
  check_sound production production_accepted

theorem production_path_counts :
    (callerPaths production).length = 2 ∧ (advancePaths production).length = 3 ∧
    (ownedCompositionPaths production).length = 2 := by decide

/-- info: 'Minerva.Verification.VavNativeContact.production_accepted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContact.production_accepted

/-- info: 'Minerva.Verification.VavNativeContact.production_contacts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContact.production_contacts

/-- info: 'Minerva.Verification.VavNativeContact.production_path_counts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContact.production_path_counts

end Minerva.Verification.VavNativeContact
