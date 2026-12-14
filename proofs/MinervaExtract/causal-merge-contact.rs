
#[allow(dead_code, missing_docs)]
mod merge_contact {
use crate::metis::{DotFun, DotSet, DotStore};

pub fn dot_fun_pure(left: DotFun<u8>, left_context: DotSet, right: DotFun<u8>, right_context: DotSet) -> DotFun<u8> {
    left.causal_merge(&left_context, &right, &right_context)
}

pub fn dot_fun_inplace(mut left: DotFun<u8>, left_context: DotSet, right: DotFun<u8>, right_context: DotSet) -> DotFun<u8> {
    left.causal_merge_from(&left_context, &right, &right_context);
    left
}

}
