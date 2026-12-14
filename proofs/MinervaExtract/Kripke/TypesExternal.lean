/- External types reached by the explorer and view admission. Reservation failure
   is an opaque payload: the search maps it to `Stop::Allocation` without inspecting
   it, so the model needs no fields. -/
import Aeneas
import ArrayIntoIterModel

open Aeneas Aeneas.Std Result ControlFlow Error

set_option linter.dupNamespace false

/-- Opaque reservation failure payload. -/
@[rust_type "alloc::collections::TryReserveError"]
structure alloc.collections.TryReserveError where
