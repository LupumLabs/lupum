open Aeneas Aeneas.Std intuitif_capture
example : Discriminant issy_emitted.SelectionError Isize := _root_.instDiscriminantSelectionErrorIsize
example : Discriminant intuitif.error.CatalogError Isize := intuitif.error.CatalogError.instDiscriminantIsize
example : Discriminant intuitif.error.SelectionError Isize := intuitif.error.SelectionError.instDiscriminantIsize
example : Discriminant intuitif.select.StepOutcome Isize := intuitif.select.StepOutcome.instDiscriminantIsize
example : Discriminant runtime.Observation Isize := runtime.Observation.instDiscriminantIsize
example : Discriminant runtime.RuntimeRefusal Isize := runtime.RuntimeRefusal.instDiscriminantIsize
example : Discriminant runtime.Transition Isize := runtime.Transition.instDiscriminantIsize
example : Discriminant continuation.PreparationError Isize := continuation.PreparationError.instDiscriminantIsize
example : Discriminant continuation.PrepareOutcome Isize := continuation.PrepareOutcome.instDiscriminantIsize
example : Discriminant continuation.ProbeOutcome Isize := continuation.ProbeOutcome.instDiscriminantIsize
example : Discriminant continuation.ObservationOutcome Isize := continuation.ObservationOutcome.instDiscriminantIsize
example : Discriminant continuation.SettlementOutcome Isize := continuation.SettlementOutcome.instDiscriminantIsize
example : Discriminant continuation.ApplicabilityError Isize := continuation.ApplicabilityError.instDiscriminantIsize
example : Discriminant continuation.ApplicablePrepareOutcome Isize := continuation.ApplicablePrepareOutcome.instDiscriminantIsize
example : Discriminant continuation.ApplicableProbeOutcome Isize := continuation.ApplicableProbeOutcome.instDiscriminantIsize
example : Discriminant continuation.ApplicableObservationOutcome Isize := continuation.ApplicableObservationOutcome.instDiscriminantIsize
example : Discriminant recorded_rows_runtime.SourceError Isize := recorded_rows_runtime.SourceError.instDiscriminantIsize
example : Discriminant recorded_rows_runtime.Observation Isize := recorded_rows_runtime.Observation.instDiscriminantIsize
example : Discriminant recorded_rows_runtime.InspectionRejection Isize := recorded_rows_runtime.InspectionRejection.instDiscriminantIsize
example : Discriminant recorded_rows_runtime.RuntimeRefusal Isize := recorded_rows_runtime.RuntimeRefusal.instDiscriminantIsize
example : Discriminant recorded_rows_runtime.InspectionError Isize := recorded_rows_runtime.InspectionError.instDiscriminantIsize
example : Discriminant recorded_rows_runtime.Transition Isize := recorded_rows_runtime.Transition.instDiscriminantIsize
example : Discriminant recorded_rows.PreparationError Isize := recorded_rows.PreparationError.instDiscriminantIsize
example : Discriminant recorded_rows.PrepareOutcome Isize := recorded_rows.PrepareOutcome.instDiscriminantIsize
example : Discriminant recorded_rows.ProbeOutcome Isize := recorded_rows.ProbeOutcome.instDiscriminantIsize
example : Discriminant recorded_rows.ObservationOutcome Isize := recorded_rows.ObservationOutcome.instDiscriminantIsize
example (value : intuitif.error.CatalogError) : read_discriminant value =
    match value with
    | .ProbeLimit _ _ => 0#isize | .InvalidProbe _ _ => 1#isize
    | .ProfileRange _ _ _ _ => 2#isize | .Refused _ => 3#isize := by rfl
example (value : intuitif.error.SelectionError) : read_discriminant value =
    match value with | .Refused _ _ _ => 0#isize | .Checker _ _ _ => 1#isize := by rfl
example (value : intuitif.select.StepOutcome) : read_discriminant value =
    match value with | .Continue _ => 0#isize | .Selected _ => 1#isize | .NoMatch _ => 2#isize := by rfl
example (value : runtime.Observation) : read_discriminant value =
    match value with | .Primary => 0#isize | .Replica => 1#isize := by rfl
example (value : runtime.RuntimeRefusal) : read_discriminant value =
    match value with | .Storage _ _ => 0#isize := by rfl
example (value : runtime.Transition) : read_discriminant value =
    match value with | .Observed _ _ => 0#isize | .Refused _ _ => 1#isize := by rfl
example (value : continuation.PreparationError) : read_discriminant value =
    match value with
    | .StaleSnapshot => 0#isize | .Rows _ => 1#isize | .Reachability _ => 2#isize
    | .Valuation _ => 3#isize | .Formula _ => 4#isize | .Query _ => 5#isize
    | .Evaluation _ => 6#isize | .Admission _ => 7#isize := by rfl
example (value : continuation.PrepareOutcome) : read_discriminant value =
    match value with
    | .Ready _ => 0#isize | .Forced _ _ _ => 1#isize
    | .NoOffers _ _ _ => 2#isize | .Failed _ _ _ => 3#isize := by rfl
example (value : continuation.ProbeOutcome) : read_discriminant value =
    match value with
    | .Continue _ => 0#isize | .Selected _ => 1#isize
    | .NoMatch _ _ _ _ => 2#isize | .Failed _ _ _ _ => 3#isize := by rfl
example (value : continuation.ObservationOutcome) : read_discriminant value =
    match value with | .Observed _ _ _ => 0#isize | .Refused _ _ => 1#isize := by rfl
example (value : continuation.SettlementOutcome) : read_discriminant value =
    match value with | .Observed _ => 0#isize | .Refused _ _ => 1#isize := by rfl
example (value : continuation.ApplicabilityError) : read_discriminant value =
    match value with
    | .Transport => 0#isize | .NotLicensed => 1#isize | .ChangedQuery => 2#isize
    | .Preparation _ => 3#isize := by rfl
example (value : continuation.ApplicablePrepareOutcome) : read_discriminant value =
    match value with | .Ready _ => 0#isize | .Failed _ _ _ _ => 1#isize := by rfl
example (value : continuation.ApplicableProbeOutcome) : read_discriminant value =
    match value with
    | .Continue _ => 0#isize | .Selected _ => 1#isize
    | .NoMatch _ _ _ _ _ => 2#isize | .Failed _ _ _ _ _ => 3#isize := by rfl
example (value : continuation.ApplicableObservationOutcome) : read_discriminant value =
    match value with | .Observed _ _ _ => 0#isize | .Refused _ _ => 1#isize := by rfl
example (value : recorded_rows_runtime.SourceError) : read_discriminant value =
    match value with | .RowLength _ _ => 0#isize | .Target _ _ _ => 1#isize | .NonPersistent _ _ _ => 2#isize := by rfl
example (value : recorded_rows_runtime.Observation) : read_discriminant value =
    match value with | .Disabled => 0#isize | .Step _ => 1#isize | .End => 2#isize := by rfl
example (value : recorded_rows_runtime.InspectionRejection) : read_discriminant value =
    match value with | .Source _ => 0#isize | .Ended _ => 1#isize | .Cursor _ _ _ => 2#isize := by rfl
example (value : recorded_rows_runtime.RuntimeRefusal) : read_discriminant value =
    match value with | .Work => 0#isize | .Storage _ _ => 1#isize := by rfl
example (value : recorded_rows_runtime.InspectionError) : read_discriminant value =
    match value with | .Rejected _ => 0#isize | .Refused _ => 1#isize := by rfl
example (value : recorded_rows_runtime.Transition) : read_discriminant value =
    match value with | .Observed _ _ => 0#isize | .Failed _ _ => 1#isize := by rfl
example (value : recorded_rows.PreparationError) : read_discriminant value =
    match value with
    | .StaleSnapshot => 0#isize | .Rows _ => 1#isize | .Reachability _ => 2#isize
    | .Valuation _ => 3#isize | .Formula _ => 4#isize | .Query _ => 5#isize
    | .Evaluation _ => 6#isize | .Closure _ => 7#isize | .Admission _ => 8#isize | .Projection => 9#isize := by rfl
example (value : recorded_rows.PrepareOutcome) : read_discriminant value =
    match value with
    | .Ready _ => 0#isize | .Reached _ => 1#isize | .CompleteAbsent _ => 2#isize
    | .NoOffers _ _ _ _ => 3#isize | .Failed _ _ _ => 4#isize := by rfl
example (value : recorded_rows.ProbeOutcome) : read_discriminant value =
    match value with
    | .Continue _ => 0#isize | .Selected _ => 1#isize
    | .NoMatch _ _ _ _ _ => 2#isize | .Failed _ _ _ _ _ => 3#isize := by rfl
example (value : recorded_rows.ObservationOutcome) : read_discriminant value =
    match value with | .Observed _ _ _ => 0#isize | .Failed _ _ => 1#isize := by rfl
