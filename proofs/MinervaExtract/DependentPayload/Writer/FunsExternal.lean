import DependentPayload.Funs
import Issy.Lifecycle.Runtime

/-! External calls are the exact existing generated implementations. -/

namespace dependent_writer

abbrev continuation.run := dependent_payload.continuation.run
abbrev release.borrowed.Borrowed.new {R X : Type} := @issy_lifecycle.release.borrowed.Borrowed.new R X
abbrev release.borrowed.Borrowed.try_release {R X : Type} := @issy_lifecycle.release.borrowed.Borrowed.try_release R X
abbrev release.borrowed.field.WriteOnce.Insts.Dependent_writerReleaseBorrowedReleaseResourceU32.try_release := issy_lifecycle.release.borrowed.field.WriteOnce.Insts.Issy_lifecycleReleaseBorrowedReleaseResourceU32.try_release
abbrev runtime.Retiring0SBorrowed.resource_mut {S R X : Type} := @issy_lifecycle.runtime.Retiring0SBorrowed.resource_mut S R X

end dependent_writer

/-- info: 'dependent_writer.continuation.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dependent_writer.continuation.run

/-- info: 'dependent_writer.release.borrowed.Borrowed.new' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.release.borrowed.Borrowed.new

/-- info: 'dependent_writer.release.borrowed.Borrowed.try_release' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dependent_writer.release.borrowed.Borrowed.try_release

/-- info: 'dependent_writer.release.borrowed.field.WriteOnce.Insts.Dependent_writerReleaseBorrowedReleaseResourceU32.try_release' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.release.borrowed.field.WriteOnce.Insts.Dependent_writerReleaseBorrowedReleaseResourceU32.try_release

/-- info: 'dependent_writer.runtime.Retiring0SBorrowed.resource_mut' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.runtime.Retiring0SBorrowed.resource_mut
