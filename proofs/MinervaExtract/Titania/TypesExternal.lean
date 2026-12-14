/- External carriers reached by the Titania extraction. -/
import Aeneas
import Span.TypesExternal

open Aeneas Aeneas.Std Result ControlFlow Error

set_option linter.dupNamespace false

/-- Allocation scratch remains opaque because no theorem observes it. -/
@[rust_type "core::mem::maybe_uninit::MaybeUninit"]
axiom core.mem.maybe_uninit.MaybeUninit (T : Type) : Type
