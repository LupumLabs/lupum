import Station.Proofs
import Minerva.Order.FiniteSupportCompatibility

/- Both environments are modeled explicitly through renamed original
   definitions. This control deliberately retains the old choice-bearing
   constants and is never imported by the next-dot core. -/
namespace Minerva.Verification.StationSupportCompatibility
open Aeneas Aeneas.Std
set_option autoImplicit false

def originalExceptionDots (entries : List Station.Counter) : Finset Nat :=
  (entries.map UScalar.val).toFinset

def originalDenote (row : Station.State) : Finset Nat :=
  Finset.Icc 1 row.floor.val ∪ originalExceptionDots row.above.entries

def originalTaggedRow (station : U32) (row : Station.State) : Station.WholeSupport :=
  ⟨(originalDenote row).image (fun counter => (station.val, counter))⟩

def originalDenoteRows : List (U32 × Station.State) → Station.WholeSupport
  | [] => pure.FrameSupport.empty
  | (station, row) :: rest =>
      pure.FrameSupport.merge (originalTaggedRow station row) (originalDenoteRows rest)

def originalDenoteWhole (context : Station.WholeState) : Station.WholeSupport :=
  originalDenoteRows context.stations.entries

def originalWholeCanonical (context : Station.WholeState) : Prop :=
  Station.RowsOrdered context.stations.entries ∧
    ∀ entry ∈ context.stations.entries, Station.Canonical entry.2 ∧ (originalDenote entry.2).Nonempty

theorem exceptionDots_function_exact : Station.exceptionDots = originalExceptionDots := by rfl

theorem denote_function_exact : Station.denote = originalDenote := by rfl

theorem taggedRow_function_exact : Station.taggedRow = originalTaggedRow := by
  funext station row
  apply pure.FrameSupport.ext
  exact Minerva.Order.FiniteSupportCompatibility.tag_exact station.val (originalDenote row)

theorem denoteRows_function_exact : Station.denoteRows = originalDenoteRows := by
  funext entries
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨station, row⟩
      rw [Station.denoteRows, originalDenoteRows, taggedRow_function_exact, ih]
      apply pure.FrameSupport.ext
      exact Minerva.Order.FiniteSupportCompatibility.unionPair_exact _ _

theorem denoteWhole_function_exact : Station.denoteWhole = originalDenoteWhole := by
  funext context
  exact congrFun denoteRows_function_exact context.stations.entries

theorem WholeCanonical_function_exact : Station.WholeCanonical = originalWholeCanonical := by rfl

/-- info: 'Minerva.Verification.StationSupportCompatibility.exceptionDots_function_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationSupportCompatibility.exceptionDots_function_exact
/-- info: 'Minerva.Verification.StationSupportCompatibility.denote_function_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationSupportCompatibility.denote_function_exact
/-- info: 'Minerva.Verification.StationSupportCompatibility.taggedRow_function_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationSupportCompatibility.taggedRow_function_exact
/-- info: 'Minerva.Verification.StationSupportCompatibility.denoteRows_function_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationSupportCompatibility.denoteRows_function_exact
/-- info: 'Minerva.Verification.StationSupportCompatibility.denoteWhole_function_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationSupportCompatibility.denoteWhole_function_exact
/-- info: 'Minerva.Verification.StationSupportCompatibility.WholeCanonical_function_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.StationSupportCompatibility.WholeCanonical_function_exact
end Minerva.Verification.StationSupportCompatibility
