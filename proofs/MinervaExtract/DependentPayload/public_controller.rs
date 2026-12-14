//! the proof-local P2 selector and finite control bookkeeping.
//!
//! The chooser receives only phase, FIFO/occupancy and, at Use only, permitted
//! query equality results and current enrolled-epoch permission bits. Packets,
//! archives and acquisition witnesses are absent. `observe` has separate access
//! to semantic permission state and rejects only environmental/observer-contract
//! violations; `None` is not a protocol response. `next_control` predicts only
//! completed-response FIFO/occupancy and must be installed after external
//! execution succeeds. Permission disclosure confers no entry authority.

/// The controller's entire stored bookkeeping; it holds no permission snapshot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Control {
    Empty,
    Only0,
    Only1,
    Both01,
    Both10,
}

/// Observer-side semantic state, not public controller memory. FIFO lists
/// exactly the occupied cells, including closed epochs that remain enrolled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Store {
    Empty,
    Only0 { open0: bool },
    Only1 { open1: bool },
    Both01 { open0: bool, open1: bool },
    Both10 { open0: bool, open1: bool },
}

/// Equality results are supplied by the licensed two-register observer.
/// An empty register never matches; distinct enrolled occurrences never both match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Request {
    Return,
    Maintain,
    RetireOldest,
    Use { equal0: bool, equal1: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReturnView {
    Empty,
    Only0,
    Only1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetireView {
    Only0,
    Only1,
    Both01,
    Both10,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Query {
    Miss,
    Slot0,
    Slot1,
}

/// All and only possible equality classes for the occupied cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UseView {
    Empty,
    Only0 {
        open0: bool,
        equal0: bool,
    },
    Only1 {
        open1: bool,
        equal1: bool,
    },
    Both01 {
        open0: bool,
        open1: bool,
        query: Query,
    },
    Both10 {
        open0: bool,
        open1: bool,
        query: Query,
    },
}

/// A public reached response boundary. Only Use reveals current permission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Boundary {
    Returning(ReturnView),
    Maintaining(Control),
    Retiring(RetireView),
    Using(UseView),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplyCode {
    Keep0,
    Keep1,
    Tick,
    Drop0,
    Drop1,
    Enter0,
    Enter1,
    Unavailable,
}

pub fn control(store: Store) -> Control {
    match store {
        Store::Empty => Control::Empty,
        Store::Only0 { .. } => Control::Only0,
        Store::Only1 { .. } => Control::Only1,
        Store::Both01 { .. } => Control::Both01,
        Store::Both10 { .. } => Control::Both10,
    }
}

/// Establish the finite boundary, independently of the selector's answer.
/// Return requires free capacity; retirement requires an enrolled cell.
/// Every truthful query equality class is admitted, even when no epoch is open.
pub fn observe(store: Store, request: Request) -> Option<Boundary> {
    match request {
        Request::Return => match store {
            Store::Empty => Some(Boundary::Returning(ReturnView::Empty)),
            Store::Only0 { .. } => Some(Boundary::Returning(ReturnView::Only0)),
            Store::Only1 { .. } => Some(Boundary::Returning(ReturnView::Only1)),
            Store::Both01 { .. } | Store::Both10 { .. } => None,
        },
        Request::Maintain => Some(Boundary::Maintaining(control(store))),
        Request::RetireOldest => match store {
            Store::Empty => None,
            Store::Only0 { .. } => Some(Boundary::Retiring(RetireView::Only0)),
            Store::Only1 { .. } => Some(Boundary::Retiring(RetireView::Only1)),
            Store::Both01 { .. } => Some(Boundary::Retiring(RetireView::Both01)),
            Store::Both10 { .. } => Some(Boundary::Retiring(RetireView::Both10)),
        },
        Request::Use { equal0, equal1 } => {
            let query = if equal0 {
                if equal1 {
                    return None;
                }
                Query::Slot0
            } else if equal1 {
                Query::Slot1
            } else {
                Query::Miss
            };
            let view = match store {
                Store::Empty => match query {
                    Query::Miss => UseView::Empty,
                    Query::Slot0 | Query::Slot1 => return None,
                },
                Store::Only0 { open0 } => match query {
                    Query::Miss => UseView::Only0 {
                        open0,
                        equal0: false,
                    },
                    Query::Slot0 => UseView::Only0 {
                        open0,
                        equal0: true,
                    },
                    Query::Slot1 => return None,
                },
                Store::Only1 { open1 } => match query {
                    Query::Miss => UseView::Only1 {
                        open1,
                        equal1: false,
                    },
                    Query::Slot1 => UseView::Only1 {
                        open1,
                        equal1: true,
                    },
                    Query::Slot0 => return None,
                },
                Store::Both01 { open0, open1 } => UseView::Both01 {
                    open0,
                    open1,
                    query,
                },
                Store::Both10 { open0, open1 } => UseView::Both10 {
                    open0,
                    open1,
                    query,
                },
            };
            Some(Boundary::Using(view))
        }
    }
}

/// Select a code without inspecting or changing any packet or execution state.
pub fn choose(boundary: Boundary) -> ReplyCode {
    match boundary {
        Boundary::Returning(view) => match view {
            ReturnView::Empty | ReturnView::Only1 => ReplyCode::Keep0,
            ReturnView::Only0 => ReplyCode::Keep1,
        },
        Boundary::Maintaining(_) => ReplyCode::Tick,
        Boundary::Retiring(view) => match view {
            RetireView::Only0 | RetireView::Both01 => ReplyCode::Drop0,
            RetireView::Only1 | RetireView::Both10 => ReplyCode::Drop1,
        },
        Boundary::Using(view) => match view {
            UseView::Empty => ReplyCode::Unavailable,
            UseView::Only0 { open0, equal0 } => {
                if equal0 && open0 {
                    ReplyCode::Enter0
                } else {
                    ReplyCode::Unavailable
                }
            }
            UseView::Only1 { open1, equal1 } => {
                if equal1 && open1 {
                    ReplyCode::Enter1
                } else {
                    ReplyCode::Unavailable
                }
            }
            UseView::Both01 {
                open0,
                open1,
                query,
            }
            | UseView::Both10 {
                open0,
                open1,
                query,
            } => match query {
                Query::Miss => ReplyCode::Unavailable,
                Query::Slot0 => {
                    if open0 {
                        ReplyCode::Enter0
                    } else {
                        ReplyCode::Unavailable
                    }
                }
                Query::Slot1 => {
                    if open1 {
                        ReplyCode::Enter1
                    } else {
                        ReplyCode::Unavailable
                    }
                }
            },
        },
    }
}

/// Recover the response-boundary control state; no execution is performed.
pub fn before(boundary: Boundary) -> Control {
    match boundary {
        Boundary::Returning(view) => match view {
            ReturnView::Empty => Control::Empty,
            ReturnView::Only0 => Control::Only0,
            ReturnView::Only1 => Control::Only1,
        },
        Boundary::Maintaining(store) => store,
        Boundary::Retiring(view) => match view {
            RetireView::Only0 => Control::Only0,
            RetireView::Only1 => Control::Only1,
            RetireView::Both01 => Control::Both01,
            RetireView::Both10 => Control::Both10,
        },
        Boundary::Using(view) => match view {
            UseView::Empty => Control::Empty,
            UseView::Only0 { .. } => Control::Only0,
            UseView::Only1 { .. } => Control::Only1,
            UseView::Both01 { .. } => Control::Both01,
            UseView::Both10 { .. } => Control::Both10,
        },
    }
}

pub fn request(boundary: Boundary) -> Request {
    match boundary {
        Boundary::Returning(_) => Request::Return,
        Boundary::Maintaining(_) => Request::Maintain,
        Boundary::Retiring(_) => Request::RetireOldest,
        Boundary::Using(view) => match view {
            UseView::Empty => Request::Use {
                equal0: false,
                equal1: false,
            },
            UseView::Only0 { equal0, .. } => Request::Use {
                equal0,
                equal1: false,
            },
            UseView::Only1 { equal1, .. } => Request::Use {
                equal0: false,
                equal1,
            },
            UseView::Both01 { query, .. } | UseView::Both10 { query, .. } => match query {
                Query::Miss => Request::Use {
                    equal0: false,
                    equal1: false,
                },
                Query::Slot0 => Request::Use {
                    equal0: true,
                    equal1: false,
                },
                Query::Slot1 => Request::Use {
                    equal0: false,
                    equal1: true,
                },
            },
        },
    }
}

/// Pure control prediction for a successfully completed selected response.
/// The caller owns packet movement, current grant acquisition/use and recording.
pub fn next_control(boundary: Boundary) -> Control {
    match boundary {
        Boundary::Returning(view) => match view {
            ReturnView::Empty => Control::Only0,
            ReturnView::Only0 => Control::Both01,
            ReturnView::Only1 => Control::Both10,
        },
        Boundary::Maintaining(store) => store,
        Boundary::Retiring(view) => match view {
            RetireView::Only0 | RetireView::Only1 => Control::Empty,
            RetireView::Both01 => Control::Only1,
            RetireView::Both10 => Control::Only0,
        },
        Boundary::Using(view) => match view {
            UseView::Empty => Control::Empty,
            UseView::Only0 { .. } => Control::Only0,
            UseView::Only1 { .. } => Control::Only1,
            UseView::Both01 { .. } => Control::Both01,
            UseView::Both10 { .. } => Control::Both10,
        },
    }
}

#[cfg(test)]
#[path = "public_controller_tests.rs"]
mod tests;
