import Minerva.Verification.VavNativeContact

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Minerva.Verification.VavNativeContactExamples

open Vav.NativeContact

-- Independently redecoded source mutants; no native typing claim.

theorem wrongGeneratorArray_rejected : check wrongGeneratorArray = false := by decide

theorem wrongAdvanceGenerator_rejected : check wrongAdvanceGenerator = false := by decide

theorem wrongAdvanceMap_rejected : check wrongAdvanceMap = false := by decide

theorem wrongAdvanceAllowance_rejected : check wrongAdvanceAllowance = false := by decide

theorem wrongAdvancePosition_rejected : check wrongAdvancePosition = false := by decide

theorem wrongAdvanceArrow_rejected : check wrongAdvanceArrow = false := by decide

theorem wrongAdvanceMode_rejected : check wrongAdvanceMode = false := by decide

theorem wrongTupleMap_rejected : check wrongTupleMap = false := by decide

theorem wrongTupleStatus_rejected : check wrongTupleStatus = false := by decide

theorem lateContinueMap_rejected : check lateContinueMap = false := by decide

theorem lateBreakMap_rejected : check lateBreakMap = false := by decide

theorem installAfterAdapter_rejected : check installAfterAdapter = false := by decide

theorem wrongAdapterSelector_rejected : check wrongAdapterSelector = false := by decide

theorem wrongResidual_rejected : check wrongResidual = false := by decide

theorem lateContinueAllowance_rejected : check lateContinueAllowance = false := by decide

theorem lateBreakAllowance_rejected : check lateBreakAllowance = false := by decide

theorem wrongComposeGenerator_rejected : check wrongComposeGenerator = false := by decide

theorem wrongComposeMap_rejected : check wrongComposeMap = false := by decide

theorem wrongComposeAllowance_rejected : check wrongComposeAllowance = false := by decide

theorem wrongComposeSelector_rejected : check wrongComposeSelector = false := by decide

theorem chargeOld_rejected : check chargeOld = false := by decide

theorem wrongChargeAllowance_rejected : check wrongChargeAllowance = false := by decide

theorem wrongChargeSelector_rejected : check wrongChargeSelector = false := by decide

theorem wrapperPosition_rejected : check wrapperPosition = false := by decide

theorem wrapperArrow_rejected : check wrapperArrow = false := by decide

theorem wrapperError_rejected : check wrapperError = false := by decide

theorem wrongChargeResidual_rejected : check wrongChargeResidual = false := by decide

theorem lateComposeReturn_rejected : check lateComposeReturn = false := by decide

theorem lateChargedReturn_rejected : check lateChargedReturn = false := by decide

theorem lateChargeOkStatus_rejected : check lateChargeOkStatus = false := by decide

theorem lateChargeErrStatus_rejected : check lateChargeErrStatus = false := by decide

theorem refusalCharges_rejected : check refusalCharges = false := by decide

theorem swappedOwnedCompose_rejected : check swappedOwnedCompose = false := by decide

theorem wrongOwnedAllowance_rejected : check wrongOwnedAllowance = false := by decide

theorem wrongOwnedSelector_rejected : check wrongOwnedSelector = false := by decide

theorem wrongRetainedMap_rejected : check wrongRetainedMap = false := by decide

theorem lateOwnedOk_rejected : check lateOwnedOk = false := by decide

theorem lateOwnedErr_rejected : check lateOwnedErr = false := by decide

theorem missingSomeArm_rejected : check missingSomeArm = false := by decide

theorem missingAdapterBreakArm_rejected : check missingAdapterBreakArm = false := by decide

theorem missingComposeErrArm_rejected : check missingComposeErrArm = false := by decide

theorem missingChargeOkArm_rejected : check missingChargeOkArm = false := by decide

theorem missingOwnedErrArm_rejected : check missingOwnedErrArm = false := by decide

theorem changedTupleArity_rejected : check changedTupleArity = false := by decide

theorem removedDrop_rejected : check removedDrop = false := by decide

theorem changedDrop_rejected : check changedDrop = false := by decide

theorem removedRestoration_rejected : check removedRestoration = false := by decide

theorem changedRestoration_rejected : check changedRestoration = false := by decide

theorem projectedOwnedDrop_rejected : check projectedOwnedDrop = false := by decide

theorem projectedSuffixDrop_rejected : check projectedSuffixDrop = false := by decide

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongGeneratorArray_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongGeneratorArray_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongAdvanceGenerator_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongAdvanceGenerator_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongAdvanceMap_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongAdvanceMap_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongAdvanceAllowance_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongAdvanceAllowance_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongAdvancePosition_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongAdvancePosition_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongAdvanceArrow_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongAdvanceArrow_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongAdvanceMode_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongAdvanceMode_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongTupleMap_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongTupleMap_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongTupleStatus_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongTupleStatus_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.lateContinueMap_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.lateContinueMap_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.lateBreakMap_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.lateBreakMap_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.installAfterAdapter_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.installAfterAdapter_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongAdapterSelector_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongAdapterSelector_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongResidual_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongResidual_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.lateContinueAllowance_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.lateContinueAllowance_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.lateBreakAllowance_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.lateBreakAllowance_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongComposeGenerator_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongComposeGenerator_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongComposeMap_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongComposeMap_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongComposeAllowance_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongComposeAllowance_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongComposeSelector_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongComposeSelector_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.chargeOld_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.chargeOld_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongChargeAllowance_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongChargeAllowance_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongChargeSelector_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongChargeSelector_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrapperPosition_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrapperPosition_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrapperArrow_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrapperArrow_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrapperError_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrapperError_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongChargeResidual_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongChargeResidual_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.lateComposeReturn_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.lateComposeReturn_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.lateChargedReturn_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.lateChargedReturn_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.lateChargeOkStatus_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.lateChargeOkStatus_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.lateChargeErrStatus_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.lateChargeErrStatus_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.refusalCharges_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.refusalCharges_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.swappedOwnedCompose_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.swappedOwnedCompose_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongOwnedAllowance_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongOwnedAllowance_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongOwnedSelector_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongOwnedSelector_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.wrongRetainedMap_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.wrongRetainedMap_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.lateOwnedOk_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.lateOwnedOk_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.lateOwnedErr_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.lateOwnedErr_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.missingSomeArm_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.missingSomeArm_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.missingAdapterBreakArm_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.missingAdapterBreakArm_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.missingComposeErrArm_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.missingComposeErrArm_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.missingChargeOkArm_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.missingChargeOkArm_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.missingOwnedErrArm_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.missingOwnedErrArm_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.changedTupleArity_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.changedTupleArity_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.removedDrop_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.removedDrop_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.changedDrop_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.changedDrop_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.removedRestoration_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.removedRestoration_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.changedRestoration_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.changedRestoration_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.projectedOwnedDrop_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.projectedOwnedDrop_rejected

/-- info: 'Minerva.Verification.VavNativeContactExamples.projectedSuffixDrop_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavNativeContactExamples.projectedSuffixDrop_rejected

end Minerva.Verification.VavNativeContactExamples
