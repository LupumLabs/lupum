/- Executable external models reached by the have-set adapter. -/
import HaveSetAdapter.Types
import Pure.FunsExternal
import ResultModel
import Station.FunsExternal

open Aeneas Aeneas.Std Result

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u64, usize, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
    (value : Std.Usize) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 value
